-- Prove2me | solution 2 for BinaryTrinomials.T20_reduced_exponent_class_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:15:18.202054+00:00
-- url     : https://prove2.me/submissions/4f024208-078f-4243-be7b-f435d19c7a20

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution (D R t : Nat) (ht : 0 < t) :
    Nat.gcd (D * t) (R * t) = Nat.gcd D R * t ∧
    (D * t) / (Nat.gcd D R * t) = D / Nat.gcd D R ∧
    (R * t) / (Nat.gcd D R * t) = R / Nat.gcd D R := by
  have hg : Nat.gcd (D * t) (R * t) = Nat.gcd D R * t := Nat.gcd_mul_right D t R
  refine ⟨hg, Nat.mul_div_mul_right D (Nat.gcd D R) ht, Nat.mul_div_mul_right R (Nat.gcd D R) ht⟩
