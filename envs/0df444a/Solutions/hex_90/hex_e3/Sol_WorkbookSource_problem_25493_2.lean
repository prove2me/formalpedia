-- Prove2me | solution 2 for WorkbookSource.problem_25493
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:02.39143+00:00
-- url     : https://prove2.me/submissions/894db200-06f4-433c-9ac6-dfe36bdf0bd8

import Mathlib
open Real Nat
theorem solution (x : ℝ) : 3 - x ≥ 0 ↔ x ≤ 3 := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
