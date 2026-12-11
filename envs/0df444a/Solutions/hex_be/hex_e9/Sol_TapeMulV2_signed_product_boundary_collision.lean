-- Prove2me | solution 1 for TapeMulV2.signed_product_boundary_collision
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:02:27.461477+00:00
-- url     : https://prove2.me/submissions/980c0f04-b582-4177-9805-195c78141ab3

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (B : Nat) (hB : 1 ≤ B) :
    let M : Int := (2 * B ^ 2 : Nat)
    ((B : Int) * (B : Int) - (-(B : Int)) * (B : Int)) = M ∧
    (B : Int) * (B : Int) ≠ (-(B : Int)) * (B : Int) := by
  have hB2 : B ^ 2 = B * B := Nat.pow_two B
  have hpos : 0 < B * B := Nat.mul_pos hB hB
  constructor
  · simp [hB2, Int.neg_mul, Int.natCast_mul]; omega
  · simp [Int.neg_mul]; omega
