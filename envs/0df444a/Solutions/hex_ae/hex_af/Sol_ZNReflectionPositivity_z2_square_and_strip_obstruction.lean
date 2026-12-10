-- Prove2me | solution 1 for ZNReflectionPositivity.z2_square_and_strip_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:20:56.264775+00:00
-- url     : https://prove2.me/submissions/2b468f3a-3a56-45df-969e-3c39ed7a224e

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution :
    (2 ^ 2 < 2 ^ (2 + 1)) ∧ (∀ k : Nat, k * k ≠ 2 ^ 7) := by
  constructor
  · decide
  · intro k hk
    match Nat.lt_or_ge k 12 with
    | Or.inr hge =>
      have : 144 ≤ k * k := Nat.mul_le_mul hge hge
      omega
    | Or.inl hlt =>
      have hle : k ≤ 11 := by omega
      have : k * k ≤ 121 := Nat.mul_le_mul hle hle
      omega
