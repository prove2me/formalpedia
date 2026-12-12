-- Prove2me | solution 1 for BealCycle14.universal_sign_absorption_55p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:48:05.463222+00:00
-- url     : https://prove2.me/submissions/6a3c7044-2886-41d3-b007-888c102c6284

import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14

theorem solution
    (x y z : Int) (r s k p : Nat) :
    (x ^ (5 * r) + y ^ (5 * s) = z ^ (p * k) →
      (x ^ r) ^ 5 + (y ^ s) ^ 5 = (z ^ k) ^ p) ∧
    (x ^ (5 * r) - y ^ (5 * s) = z ^ (p * k) →
      (x ^ r) ^ 5 + (-(y ^ s)) ^ 5 = (z ^ k) ^ p) := by
  have pow_mul_int : ∀ (a : Int) (u v : Nat), (a ^ v) ^ u = a ^ (u * v) := by
    intro a u v
    rw [← Int.pow_mul, Nat.mul_comm v u]
  have neg_pow5 : ∀ (a : Int), (-a) ^ 5 = -(a ^ 5) := by
    intro a
    simp [Int.pow_succ, Int.neg_mul, Int.mul_neg]
  have hx : (x ^ r) ^ 5 = x ^ (5 * r) := pow_mul_int x 5 r
  have hy : (y ^ s) ^ 5 = y ^ (5 * s) := pow_mul_int y 5 s
  have hz : (z ^ k) ^ p = z ^ (p * k) := pow_mul_int z p k
  refine ⟨?_, ?_⟩
  · intro h; rw [hx, hy, hz]; exact h
  · intro h; rw [neg_pow5, hx, hy, hz]; omega
