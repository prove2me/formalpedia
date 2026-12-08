-- Prove2me | solution 2 for WorkbookSource.problem_35661
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:25:00.70246+00:00
-- url     : https://prove2.me/submissions/4bcb94b3-8269-46b2-ab30-15ed6af68201

import Mathlib
open Real Nat
theorem solution (h : 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 ≠ 0) : 1 * 2 * 3 * 4 * 5 * 6 * 7 * 8 / (1 + 2 + 3 + 4 + 5 + 6 + 7 + 8) = 1120 := by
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
