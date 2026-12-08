-- Prove2me | solution 2 for WorkbookSource.problem_28348
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:02.347599+00:00
-- url     : https://prove2.me/submissions/d1894e46-71db-4fcd-b2cf-e50c3286343d

import Mathlib
open Real Nat
theorem solution (x y : ℝ) : Continuous fun p : ℝ × ℝ => sin (p.1^2 + p.2^2) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
