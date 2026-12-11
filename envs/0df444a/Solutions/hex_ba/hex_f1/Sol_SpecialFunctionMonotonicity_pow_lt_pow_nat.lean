-- Prove2me | solution 1 for SpecialFunctionMonotonicity.pow_lt_pow_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:59:37.220576+00:00
-- url     : https://prove2.me/submissions/5ee65ef7-aec8-43e1-8103-4f6a9efc76df

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (a b : Nat) (hab : a < b) : ∀ k : Nat, 1 ≤ k → a ^ k < b ^ k
  | 0, hk => by omega
  | 1, _ => by simp only [Nat.pow_one]; exact hab
  | k + 2, _ => by
    have ih := solution a b hab (k + 1) (by omega)
    have hb : 0 < b := by omega
    have h1 : a ^ (k + 2) = a ^ (k + 1) * a := by grind
    have h2 : b ^ (k + 2) = b ^ (k + 1) * b := by grind
    rw [h1, h2]
    have hle : a ^ (k + 1) * a ≤ a ^ (k + 1) * b := Nat.mul_le_mul_left _ (by omega)
    have hlt : a ^ (k + 1) * b < b ^ (k + 1) * b := Nat.mul_lt_mul_of_pos_right ih hb
    omega
