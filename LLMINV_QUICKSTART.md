# LLMINV quick start: Kind 2 with qwen3.5:35b

How to build the `llm-inv-gen` branch of Kind 2, run its LLM invariant
generator (LLMINV) with a local `qwen3.5:35b` model on
`examples/llm_inv_hard.lus`, and measure the model's inference rate.

Commands are for Linux or macOS. On Windows, use WSL, or Git Bash for Kind 2
together with the Windows Ollama app.

## 1. Get the branch

Checkout `llm-inv-gen`.

## 2. Install Ollama and the model

Install Ollama from <https://ollama.com/download>. On Linux:

```bash
curl -fsSL https://ollama.com/install.sh | sh
```

Then download the model (22 GB):

```bash
ollama pull qwen3.5:35b
ollama list                            # qwen3.5:35b must be listed
```

The model needs about 24 GB of GPU and system memory together. Whatever
does not fit on the GPU runs on the CPU, more slowly.

Ollama must be running: the desktop app starts it; otherwise run
`ollama serve` in another terminal. Check it with
`curl http://127.0.0.1:11434/api/tags`.

## 3. Run Kind 2 with LLMINV

```bash
./bin/kind2 --enable LLMINV --llm_model qwen3.5:35b \
  --llm_max_tokens 32768 --timeout 600 examples/llm_inv_hard.lus
```

- `--enable LLMINV` runs the LLM engine alone. The property `x <> 1000`
  needs the invariant `x mod 3 = 0`, which the default engines do not find
  (they stop at "unknown").
- The first request loads the model into memory, which can take a minute
  or more.
- Expected result: `InvProp[...]: valid (k=2)`, with the note
  `LLMINV: proved ... with the model's candidates`. In our runs this took
  about 40–190 s with qwen3.5:35b, depending on the hardware and on how
  long the model reasons.

Every request to the model is recorded in `kind2-llm-log/`:
`<time>-<property>.md` (prompts, the model's thinking and answer, and how
each candidate invariant was checked), `.request.json` (the exact request)
and `.json` (the model's raw streamed answer).

## 5. Measure the inference rate

```bash
python3 scripts/llm-invgen/token_rate.py kind2-llm-log/<record>.json
```

It prints, for each request, the generation rate in tokens per second:

```
 tokens/s   tokens  seconds  record
     22.4      989     44.2  20261218-070206-814-InvProp_L16C3_.json
```

It counts the streamed pieces of the raw answer (about one token each) and
divides by the time between the first and the last piece, from Ollama's
timestamps. Loading the model and reading the prompt come before the first
piece and are not counted. 

For reference, on an RTX 3080 Ti (12 GB) with
32 GB of RAM, qwen3.5:35b generated about 15–22 tokens/s.

Also, note that this way of calculating the inference rate is approximate and is just used to compare relative performance between machines.
