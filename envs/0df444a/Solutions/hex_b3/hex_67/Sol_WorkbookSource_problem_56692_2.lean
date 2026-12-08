-- Prove2me | solution 2 for WorkbookSource.problem_56692
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:06.992039+00:00
-- url     : https://prove2.me/submissions/cc3fd84d-9198-4417-a28f-11519c95c7db

import Mathlib
open Real Nat
theorem solution : 3! * 4 * 5 / 2 - 1 = 59 := by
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
