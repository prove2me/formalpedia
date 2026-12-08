-- Prove2me | solution 2 for WorkbookSource.problem_28161
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:06.981484+00:00
-- url     : https://prove2.me/submissions/b543b122-d484-443c-a32b-4be0b45c42c9

import Mathlib
open Real Nat
theorem solution :
  7! / (3! * 3!) = 140 := by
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
