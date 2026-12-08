-- Prove2me | solution 2 for WorkbookSource.problem_43903
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:14.286392+00:00
-- url     : https://prove2.me/submissions/7a656a11-9fc3-43f5-878a-a16cb392f618

import Mathlib
open Real
theorem solution (a b c : ℝ) : a + (b + c) / 2 = (a + b) / 2 + (a + c) / 2 := by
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
