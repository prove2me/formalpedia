-- Prove2me | solution 1 for BinaryTrinomials.T20_reduced_exponent_class_invariance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:55:32.866496+00:00
-- url     : https://prove2.me/submissions/4a5e3a0f-ddf2-4251-bb08-4b12792fd568

import Mathlib

theorem solution (D R t : Nat) (ht : 0 < t) :
    Nat.gcd (D * t) (R * t) = Nat.gcd D R * t ∧
    (D * t) / (Nat.gcd D R * t) = D / Nat.gcd D R ∧
    (R * t) / (Nat.gcd D R * t) = R / Nat.gcd D R := by
  refine ⟨Nat.gcd_mul_right _ _ _, ?_, ?_⟩ <;> exact Nat.mul_div_mul_right _ _ ht
