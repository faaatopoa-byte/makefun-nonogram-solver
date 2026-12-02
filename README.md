[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/faaatopoa-byte/makefun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/faaatopoa-byte/makefun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram Solver

A nonogram solver built from an exact line DP, constraint propagation, and cell probing, with belief-propagation decimation, DFS restarts, and min-conflicts local search on top for the hard 60–70 puzzles. Search budgets count DP steps instead of wall-clock time, so two runs always produce byte-identical output. Every puzzle gets a format-valid answer file, even when the budget runs out mid-search, and solved grids are re-verified against all clues before they are written.

## Run locally

```sh
MAKEFUN_INPUT_DIR=/input MAKEFUN_OUTPUT_DIR=/output node main.ts
```

Reads `/input/<id>/puzzle.txt` for each instance id and writes `/output/<id>/solution.txt` (`#` filled, `.` empty, one row per line). No dependencies; plain Node 22.

MIT. See `LICENSE`.
