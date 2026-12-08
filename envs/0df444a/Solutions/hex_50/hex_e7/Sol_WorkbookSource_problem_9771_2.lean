-- Prove2me | solution 2 for WorkbookSource.problem_9771
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:24.82882+00:00
-- url     : https://prove2.me/submissions/fd413caf-4006-48b0-ba68-3c4db72809ba

import Mathlib
open Real Nat
theorem solution (x : ℝ) : 4 * (-(Real.cos x) ^ 2 + Real.cos x + 1 / 2) = 4 * (-((Real.cos x) - 1 / 2) ^ 2 + 3 / 4) := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
