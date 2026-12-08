-- Prove2me | solution 2 for WorkbookSource.problem_10832
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:05.160524+00:00
-- url     : https://prove2.me/submissions/cb618b77-85d8-4911-8325-39a86c695c4f

import Mathlib
open Real Nat
theorem solution : 10! % 13 = 6 := by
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
