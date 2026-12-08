-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.markedSuffixShiftEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:29.819938+00:00
-- url     : https://prove2.me/submissions/c03685da-bae7-4627-91e2-bec33b99b27c

import Mathlib
set_option autoImplicit false
theorem solution
    (j i : Nat) : j + 1 + i = j + (1 + i) := by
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
