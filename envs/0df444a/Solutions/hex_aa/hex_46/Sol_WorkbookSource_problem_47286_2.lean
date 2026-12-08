-- Prove2me | solution 2 for WorkbookSource.problem_47286
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:03.367793+00:00
-- url     : https://prove2.me/submissions/678b3651-d391-4492-89c0-aa18087e99aa

import Mathlib
open Real Nat
theorem solution (a : ℕ) : 20 * 21 + 2021 = 2441 := by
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
