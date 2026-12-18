"""Inference rate of the LLMINV requests recorded by Kind 2.

    python scripts/llm-invgen/token_rate.py [path ...]

Each path is a record (.md), a raw answer (.json) or a folder searched for
raw answers; the default is kind2-llm-log. For each request it prints the
generation rate in tokens per second: the number of streamed pieces that
carry text (about one token each), divided by the time between the first
and the last of them, from the server's timestamps. Loading the model and
reading the prompt happen before the first piece and are not counted.

Requests cut by the end of the analysis keep no raw answer and are skipped.
"""
import json
import os
import sys
from datetime import datetime


def stamp(s):
    """Seconds of an Ollama created_at time, e.g. 2026-12-18T13:10:33.97Z"""
    s = s.rstrip("Z")
    base, _, frac = s.partition(".")
    return datetime.fromisoformat(base).timestamp() + float("0." + (frac or "0"))


def rate(path):
    """Streamed pieces of a raw answer and the seconds they span."""
    times = []
    with open(path, encoding="utf-8", errors="replace") as f:
        for line in f:
            line = line.strip()
            if not line.startswith("{"):
                continue
            try:
                o = json.loads(line)
            except ValueError:
                continue
            msg = o.get("message") or {}
            if msg.get("thinking") or msg.get("content"):
                times.append(stamp(o["created_at"]))
    if len(times) > 1 and times[-1] > times[0]:
        return len(times), times[-1] - times[0]
    return None


def raw_answers(paths):
    for p in paths:
        if os.path.isdir(p):
            for d, _, files in os.walk(p):
                for f in sorted(files):
                    if f.endswith(".json") and not f.endswith(".request.json"):
                        yield os.path.join(d, f)
        elif p.endswith(".md"):
            yield p[:-3] + ".json"
        else:
            yield p


def main():
    paths = sys.argv[1:] or ["kind2-llm-log"]
    rows = []
    for path in raw_answers(paths):
        if os.path.exists(path):
            r = rate(path)
            if r:
                rows.append((path, *r))
    if not rows:
        sys.exit("no recorded answer with a raw stream found in " + ", ".join(paths))
    print(f"{'tokens/s':>9}  {'tokens':>7}  {'seconds':>7}  record")
    for path, tokens, seconds in rows:
        print(f"{tokens / seconds:9.1f}  {tokens:7d}  {seconds:7.1f}  {os.path.basename(path)}")
    total_tokens = sum(t for _, t, _ in rows)
    total_seconds = sum(s for _, _, s in rows)
    print(f"\noverall: {total_tokens / total_seconds:.1f} tokens/s over {len(rows)} request(s), "
          f"{total_tokens} tokens in {total_seconds:.1f} s of generation")


if __name__ == "__main__":
    main()
