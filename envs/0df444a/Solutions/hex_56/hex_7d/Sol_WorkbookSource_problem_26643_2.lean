-- Prove2me | solution 2 for WorkbookSource.problem_26643
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:07.956265+00:00
-- url     : https://prove2.me/submissions/3b9c7b69-303b-47e3-881e-de47ea509c55

import Mathlib
open Real Nat
theorem solution (x : ℕ) (h : 2 * x + 5 = 17) : x = 6 := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
