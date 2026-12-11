(* This file is part of the Kind 2 model checker.

   Copyright (c) 2026 by the Board of Trustees of the University of Iowa

   Licensed under the Apache License, Version 2.0 (the "License"); you
   may not use this file except in compliance with the License.  You
   may obtain a copy of the License at

   http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
   implied. See the License for the specific language governing
   permissions and limitations under the License.

*)

(* LLM-based invariant generation engine (LLMINV).

  For each property that is still unknown, ask the model for candidate
  invariants. Candidates are read from the thinking and the answer as they
  arrive, and checked and broadcast without waiting for the end (see
  {!LlmStream}): the request ends as soon as the property is proved.
  Multi-round feedback remains future work.

   All the state of the engine is local to [main]: an engine abandoned
   at the end of an analysis may still be running when the next
   analysis starts its own LLMINV. *)

module Client = LlmClient
module Prompt = LlmPrompt

let on_exit _ = ()

(* Create [dir] and its missing parents. *)
let rec mkdir_p dir =
  if not (Sys.file_exists dir) then (
    let parent = Filename.dirname dir in
    if parent <> dir then mkdir_p parent ;
    try Sys.mkdir dir 0o755 with Sys_error _ when Sys.file_exists dir -> ()
  )

let sanitize s =
  let s = String.map (fun c ->
    match c with
    | 'a'..'z' | 'A'..'Z' | '0'..'9' | '-' | '_' -> c
    | _ -> '_') s
  in
  if String.length s > 60 then String.sub s 0 60 else s

let timestamp () =
  let t = Unix.gettimeofday () in
  let tm = Unix.localtime t in
  Printf.sprintf "%04d%02d%02d-%02d%02d%02d-%03d"
    (tm.Unix.tm_year + 1900) (tm.Unix.tm_mon + 1) tm.Unix.tm_mday
    tm.Unix.tm_hour tm.Unix.tm_min tm.Unix.tm_sec
    (int_of_float (Float.rem t 1.0 *. 1000.))

let opt_int = function Some i -> string_of_int i | None -> "?"

(* Write one exchange as Markdown, and the raw answer as JSON next to
   it. Returns the path of the Markdown file. *)
(* Also writes, next to the record, the request body exactly as it was sent
   ([request], absent for a replay) and the server's raw answer. *)
let record ~dir ~prop ~round ~(prompt : Prompt.t) ~request ~checking result =
  mkdir_p dir ;
  let base =
    Filename.concat dir
      (Printf.sprintf "%s-%s" (timestamp ()) (sanitize prop))
  in
  let md = base ^ ".md" in
  Out_channel.with_open_bin md (fun oc ->
    let p fmt = Printf.fprintf oc fmt in
    p "# LLMINV exchange: %s\n\n" prop ;
    p "- input: %s\n" (Flags.input_file ()) ;
    p "- round: %d\n" round ;
    p "- model: %s at %s\n" (Flags.Llm.model ()) (Flags.Llm.endpoint ()) ;
    p "- num_ctx: %d, estimated prompt tokens: %d\n"
      (Flags.Llm.num_ctx ()) prompt.approx_tokens ;
    ( match result with
      | Ok (r : Client.response) ->
        p "- prompt tokens seen by the model: %s\n" (opt_int r.prompt_tokens) ;
        p "- generated tokens: %s\n" (opt_int r.completion_tokens) ;
        p "- stop reason: %s\n"
          (match r.done_reason with Some s -> s | None -> "?") ;
        p "- wall time: %.1f s\n" r.wall_seconds
      | Error msg -> p "- error: %s\n" msg ) ;
    p "\n## System prompt\n\n%s\n\n## User prompt\n\n%s\n"
      prompt.system prompt.user ;
    ( match result with
      | Ok r ->
        ( match r.thinking with
          | Some t -> p "\n## Model thinking\n\n%s\n" t
          | None -> () ) ;
        p "\n## Model answer\n\n%s\n" r.content
      | Error _ -> () ) ;
    if checking <> "" then
      p "\n## Checking of the candidates\n\n%s\n" checking
  ) ;
  Option.iter (fun body ->
    Out_channel.with_open_bin (base ^ ".request.json") (fun oc ->
      output_string oc body)) request ;
  ( match result with
    | Ok r ->
      Out_channel.with_open_bin (base ^ ".json") (fun oc ->
        output_string oc r.raw)
    | Error _ -> () ) ;
  md

(* Properties still worth asking about. *)
let unknown_props sys =
  TransSys.get_real_properties sys
  |> List.filter (fun p ->
    not (Property.prop_status_known (Property.get_prop_status p)))

exception Server_unavailable

(* Write to the standard error, outside of the log: kmoxi turns the log
   off to keep its standard output a clean SMT-LIB response, so
   [--llm_print] is the only way to watch the engine there. One write per
   message, so that messages of other domains do not interleave. *)
let eprint fmt =
  Format.kasprintf (fun s -> prerr_string s ; flush stderr) fmt

let print_level () = Flags.Llm.print ()

(* Log [msg], and also print it on the standard error under
   [--llm_print]. *)
let say level msg =
  KEvent.log level "%s" msg ;
  if print_level () <> `None then eprint "%s\n" msg

let section title body =
  Printf.sprintf "----- %s -----\n%s\n" title (String.trim body)

let print_exchange ~name ~(prompt : Prompt.t) ~path result =
  match print_level () with
  | `None -> ()
  | level ->
    let all = level = `All in
    let prompts =
      if all then
        section "system prompt" prompt.system
        ^ section "user prompt" prompt.user
      else ""
    in
    let body =
      match result with
      | Ok (r : Client.response) ->
        let thinking =
          match r.thinking with
          | Some t when all -> section "model thinking" t
          | _ -> ""
        in
        let answer =
          if String.trim r.content = "" then "(empty)" else r.content
        in
        thinking ^ section "model answer" answer
      | Error msg -> section "request failed" msg
    in
    let record =
      match path with Some p -> "full record: " ^ p ^ "\n" | None -> ""
    in
    eprint "\n===== LLMINV: %s =====\n%s%s%s\n" name prompts body record

let main in_sys param sys =

  (* Keep the local system up to date and react to termination. Called
     between requests and every 100 ms while waiting for an answer. *)
  let poll () =
    KEvent.check_termination () ;
    KEvent.recv () |> KEvent.update_trans_sys in_sys param sys |> ignore
  in

  (* One request about [prop], the [round]-th. From the second on, the
     prompt also tells how the earlier candidates were checked. *)
  let ask ~round (base_prompt : Prompt.t) session prop =
    let name = prop.Property.prop_name in
    LlmStream.new_round session ;
    let prompt =
      match LlmStream.feedback session with
      | "" -> base_prompt
      | feedback ->
        { base_prompt with
          user = base_prompt.user ^ "\n\n" ^ feedback ;
          approx_tokens =
            base_prompt.approx_tokens + String.length feedback / 2 }
    in
    let num_ctx = Flags.Llm.num_ctx () in
    if round = 1 then (
      if Flags.Llm.print_ts () = `Normal then
        eprint "\n===== LLMINV: %s =====\n%s\n" name prompt.user ;
      if prompt.approx_tokens > num_ctx then
        Printf.sprintf
          "LLMINV: the prompt for %s is about %d tokens, more than \
           --llm_num_ctx %d; the model will not see its beginning."
          name prompt.approx_tokens num_ctx
        |> say L_warn
    ) ;
    Printf.sprintf "LLMINV: asking %s about %s, round %d (about %d tokens)"
      (Flags.Llm.model ()) name round prompt.approx_tokens
    |> say L_note ;
    (* Candidates are checked as they arrive, and the request stops when the
       property is proved. A failure to check never ends the engine. *)
    let checking f =
      try f () with
      | Client.Stop -> raise Client.Stop
      | KEvent.Terminate as e -> raise e
      (* Solvers killed under the engine while the analysis ends *)
      | e when EngineDomains.is_terminating () -> raise e
      | e ->
        say L_warn
          ("LLMINV: candidate checking failed: " ^ Printexc.to_string e)
    in
    (* Text received so far, for the record of an interrupted request *)
    let got_thinking = Buffer.create 4096 and got_content = Buffer.create 1024 in
    let on_text ~thinking ~content =
      Buffer.add_string got_thinking thinking ;
      Buffer.add_string got_content content ;
      checking (fun () ->
        LlmStream.feed session ~thinking ~content ;
        LlmStream.maybe_check session)
    in
    let poll_and_check () =
      poll () ;
      checking (fun () -> LlmStream.maybe_check session)
    in
    (* The request exactly as it is sent, also written to the record. None
       is sent when the answer is replayed. *)
    let request =
      match Flags.Llm.replay () with
      | Some _ -> None
      | None ->
        Some (Client.request_body ~model:(Flags.Llm.model ())
                ~num_ctx ~max_tokens:(Flags.Llm.max_tokens ())
                ~think:(Flags.Llm.think ())
                ~system:prompt.system ~user:prompt.user)
    in
    let write_record result =
      let checking = LlmStream.summary session in
      KEvent.log L_info "@[<v>LLMINV: candidates for %s:@,%s@]" name checking ;
      let dir = Flags.Llm.log_dir () in
      try Some (record ~dir ~prop:name ~round ~prompt ~request ~checking result)
      with Sys_error msg ->
        KEvent.log L_warn "LLMINV: cannot write to %s: %s" dir msg ;
        None
    in
    let start = Unix.gettimeofday () in
    (* When Kind 2 ends during the request (timeout, property proved by
       another engine), the record keeps what the model produced so far. *)
    let interrupted () =
      let thinking = Buffer.contents got_thinking in
      Ok { Client.content = Buffer.contents got_content ;
           thinking = (if thinking = "" then None else Some thinking) ;
           prompt_tokens = None ; completion_tokens = None ;
           done_reason = Some "interrupted" ; server_seconds = None ;
           wall_seconds = Unix.gettimeofday () -. start ; raw = "" }
    in
    let result =
      try
      Fun.protect ~finally:(fun () -> LlmStream.close session) (fun () ->
        let result =
          try
            Ok (match Flags.Llm.replay (), request with
              | Some path, _ ->
                let r = Client.replay path in
                ( try
                    on_text
                      ~thinking:(Option.value ~default:"" r.thinking)
                      ~content:r.content
                  with Client.Stop -> () ) ;
                r
              | None, Some body ->
                Client.chat ~on_text ~poll:poll_and_check
                  ~endpoint:(Flags.Llm.endpoint ())
                  ~timeout:(Flags.Llm.timeout ()) ~body
              | None, None -> assert false)
          with Client.Error msg -> Error msg
        in
        (* What is left once the model is done *)
        ( match result with
          | Ok _ when not (LlmStream.proved session) ->
            ( try
                checking (fun () ->
                  LlmStream.flush session ;
                  LlmStream.maybe_check ~force:true session)
              with Client.Stop -> () )
          | _ -> () ) ;
        result)
      with e ->
        let bt = Printexc.get_raw_backtrace () in
        ( try ignore (write_record (interrupted ())) with _ -> () ) ;
        Printexc.raise_with_backtrace e bt
    in
    let path = write_record result in
    let where = match path with Some p -> ", recorded in " ^ p | None -> "" in
    match result with
    | Ok r ->
      if LlmStream.proved session then
        Printf.sprintf "LLMINV: proved %s with the model's candidates" name
        |> say L_note ;
      Printf.sprintf
        "LLMINV: answer for %s after %.1f s (%s prompt tokens, %s \
         generated)%s"
        name r.wall_seconds (opt_int r.prompt_tokens)
        (opt_int r.completion_tokens) where
      |> say L_note ;
      ( match r.prompt_tokens with
        | Some n when n >= num_ctx ->
          Printf.sprintf
            "LLMINV: the model saw %d prompt tokens, the whole context: \
             the prompt was probably truncated." n
          |> say L_warn
        | _ -> () ) ;
      let answer_state () =
        if String.trim r.content = "" then "empty" else "cut short"
      in
      ( match r.done_reason with
        | Some "length" ->
          Printf.sprintf
            "LLMINV: the model ran out of tokens after %s prompt and %s \
             generated tokens, so its answer is %s. Raise --llm_max_tokens \
             or --llm_num_ctx, or try --llm_think false."
            (opt_int r.prompt_tokens) (opt_int r.completion_tokens)
            (answer_state ())
          |> say L_warn
        | Some "timeout" ->
          Printf.sprintf
            "LLMINV: the model ran out of time after %.0f s, so its answer \
             is %s. Raise --llm_timeout, lower --llm_max_tokens, or try \
             --llm_think false."
            r.wall_seconds (answer_state ())
          |> say L_warn
        | _ -> () ) ;
      KEvent.log L_info "@[<v>LLMINV: answer for %s:@,%s@]" name r.content ;
      print_exchange ~name ~prompt ~path result
    | Error msg ->
      Printf.sprintf "LLMINV: request for %s failed: %s%s" name msg where
      |> say L_warn ;
      print_exchange ~name ~prompt ~path result ;
      raise Server_unavailable
  in

  (* Rounds of requests: each round asks once about every property still
     unknown, so that no property waits for all the rounds of another. A
     property stops being asked about when it is settled, by this engine or
     another, after --llm_rounds requests, or after [max_idle] requests in a
     row without a new candidate. A replayed answer is read once. *)
  let max_rounds =
    if Flags.Llm.replay () <> None then 1 else Flags.Llm.rounds ()
  in
  let max_idle = 2 in
  let settled prop =
    Property.prop_status_known
      (TransSys.get_prop_status sys prop.Property.prop_name)
  in
  let loop analysis props =
    (* Prompt and session of a property, made when first asked about *)
    let states = Hashtbl.create 7 in
    let state prop =
      let name = prop.Property.prop_name in
      match Hashtbl.find_opt states name with
      | Some s -> s
      | None ->
        let prompt = Prompt.mk in_sys analysis sys prop in
        let session =
          LlmStream.create ~interval:(Flags.Llm.check_interval ())
            in_sys sys prop prompt.rendered
        in
        Hashtbl.replace states name (prompt, session) ;
        prompt, session
    in
    let rec rounds round active =
      if active <> [] && (max_rounds <= 0 || round <= max_rounds) then (
        let active =
          List.filter_map (fun (prop, idle) ->
            poll () ;
            (* Settled by other engines in the meantime *)
            if settled prop then None
            else (
              let prompt, session = state prop in
              ask ~round prompt session prop ;
              if LlmStream.proved session || settled prop then None
              else if LlmStream.distinct_this_round session > 0 then
                Some (prop, 0)
              else if idle + 1 >= max_idle then (
                Printf.sprintf
                  "LLMINV: no new candidate for %s in %d requests in a row: \
                   no more requests about it"
                  prop.Property.prop_name max_idle
                |> say L_note ;
                None)
              else Some (prop, idle + 1)
            )) active
        in
        rounds (round + 1) active
      )
    in
    rounds 1 (List.map (fun p -> p, 0) props)
  in

  let check analysis =
    if Flags.Llm.check_ts () then
      let msg =
        match LlmTransSys.check analysis with
        | LlmTransSys.Equivalent ->
          "LLMINV: check of the transition system: equivalent"
        | LlmTransSys.Different what ->
          "LLMINV: check of the transition system: DIFFERENT " ^ what
        | LlmTransSys.Inconclusive what ->
          "LLMINV: check of the transition system: inconclusive on " ^ what
      in
      eprint "%s\n" msg
  in

  if Flags.Llm.print_ts () = `Raw then
    eprint "%a@." (TransSys.pp_print_subsystems true) sys ;

  match unknown_props sys with
  | [] -> KEvent.log L_info "LLMINV: no unknown property."
  | props ->
    (* The analysis must never depend on this engine: a failure, of the
       model server or to read the system, only ends the engine. *)
    try
      let analysis = LlmTransSys.analyze sys in
      check analysis ;
      loop analysis props
    with
    | Server_unavailable -> ()
    | KEvent.Terminate as e -> raise e
    | e when not (EngineDomains.is_terminating ()) ->
      say L_warn ("LLMINV: giving up: " ^ Printexc.to_string e)
