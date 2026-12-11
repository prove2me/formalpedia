-- Prove2me | solution 2 for YM190.mul_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:49:47.177746+00:00
-- url     : https://prove2.me/submissions/26017ab3-1b54-4575-83df-b86aacc5ebcb

import Theorems.hex_bb.hex_35.Thm_YM190_mul_add_c
import Theorems.hex_82.hex_53.Thm_YM190_mul_succ_c

open YM190

theorem solution (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    rw [mul_succ_c, mul_succ_c, mul_add_c, ih]
