-- Prove2me | solution 1 for CoadjointFlagSync.two_sq_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:58:14.390667+00:00
-- url     : https://prove2.me/submissions/d336a36f-86dd-4b0d-a7f1-246560d5a1f6

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (a b : Int) :
    2 * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
  have hba : b * a = a * b := Int.mul_comm b a
  rw [hba]
  omega
