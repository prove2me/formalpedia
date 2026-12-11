-- Prove2me | solution 2 for YM190.mul_comm_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:48:57.283987+00:00
-- url     : https://prove2.me/submissions/980e799e-1cb3-4e83-a289-8f55e7ad1b74

import Theorems.hex_82.hex_53.Thm_YM190_mul_succ_c
import Theorems.hex_13.hex_ec.Thm_YM190_succ_mul_c
import Theorems.hex_fa.hex_98.Thm_YM190_zero_mul_c

open YM190

theorem solution (a b : Nat) : a * b = b * a := by
  induction b with
  | zero => exact (zero_mul_c a).symm
  | succ k ih =>
    rw [mul_succ_c, ih, succ_mul_c]
