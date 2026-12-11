-- Prove2me | solution 2 for CoadjointFlagSync.three_sq_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T05:07:12.788835+00:00
-- url     : https://prove2.me/submissions/ce3d5bcf-a1c7-4213-94c7-b4574f639956

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (a b c : Int) :
    3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c)
      = (a - b) * (a - b) + (a - c) * (a - c) + (b - c) * (b - c) := by
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
  have h1 : b * a = a * b := Int.mul_comm b a
  have h2 : c * a = a * c := Int.mul_comm c a
  have h3 : c * b = b * c := Int.mul_comm c b
  rw [h1, h2, h3]
  omega
