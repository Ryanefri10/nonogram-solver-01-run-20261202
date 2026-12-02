# Nonogram Solver — make.fun nonogram-solver-01-run-20261202

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![make.fun rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Ryanefri10/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![make.fun reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Ryanefri10/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A nonogram (paint-by-numbers) solver for the [make.fun bounty "Build the best nonogram solver"](https://make.fun/bounty/nonogram-solver-01-run-20261202) (nonogram-solver-01-run-20261202, $150 pot, top 50). One run answers all 10 puzzles of a set in `main.ts` (Node 22, stdlib only, nothing installed).

## How it works

- **Exact line solver** — forward/backward dynamic programming over block
  placements: for each row/column it computes the cells every consistent
  placement agrees on, plus the placement count (capped).
- **Propagation** — line-solves dirty rows/columns to a fixed point, with
  cached placement counts for branching.
- **Probing** — each unknown cell is tried both ways on a copy; a value that
  contradicts is ruled out and cells both trials agree on are kept. On a
  huge unknown set a scout pass tries the first few hundred cells first:
  if almost nothing is determined the puzzle is loose and a full probe
  pass would burn work for nothing.
- **Search** — depth-first search branching on the line with the fewest
  consistent placements, trying each placement in turn (single-cell
  fallback when a line has too many placements to enumerate). On puzzles
  probing can dent, every search node is probed first (per-node work cap);
  on loose puzzles the search gets only a short budget.
- **Deterministic by construction** — budgets are counted in line analyses,
  never in wall time; no clock, no randomness, no environment reads. Two
  executions produce byte-identical outputs.

## Local verification (practice set)

- Practice score: **600,000** — 6/10 puzzles solved (i001–i006), house
  baseline line-guess 1.0.0 scores 200,000 (2/10).
- Two runs, byte-identical outputs (`diff -r` clean), ~4 s per run.
- Freshly generated sets (kit generator, 3 seeds): 400,000 / 600,000 /
  600,000. The 60–70 tier is loose by construction (every line has tens of
  thousands of placements; the kit's own reference search also fails those
  draws within 3M line-solves), and some 40–50 draws are equally hard.

## Run it

```sh
MAKEFUN_INPUT_DIR=<input-dir> MAKEFUN_OUTPUT_DIR=<output-dir> node main.ts
```

Reads `<input>/<id>/puzzle.txt` for every id and writes
`<output>/<id>/solution.txt` (`#` filled, `.` empty, one line per row).
