-- Prove2me | solution 2 for WorkbookSource.problem_34538
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:05.192743+00:00
-- url     : https://prove2.me/submissions/31d3f81c-e954-4bee-86e8-7fc3660c5427

import Mathlib
open Real Nat
theorem solution (a b c : ℝ) : (a^2 - a * b + b^2 - (a + b) / 2)^2 + (b^2 - b * c + c^2 - (b + c) / 2)^2 + (c^2 - c * a + a^2 - (c + a) / 2)^2 ≥ 0 := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
