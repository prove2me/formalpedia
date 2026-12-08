-- Prove2me | solution 2 for WorkbookSource.problem_6696
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:34.944169+00:00
-- url     : https://prove2.me/submissions/98c5c2db-7e13-41f9-8688-5f8c256d0f1c

import Mathlib
open Real Nat
theorem solution (a b c d e f : ℝ) : (b - a) * (d - c) * (f - e) - (b - c) * (d - e) * (f - a) + (b - c) * (a - e) * (f - d) + (c - a) * (e - f) * (d - b) = 0 := by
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
