-- Prove2me | solution 1 for FoldedCubeStarConesSNF.pow2_mul_odd_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:16:52.746653+00:00
-- url     : https://prove2.me/submissions/91e9813f-8b44-4e9d-a90a-4e7e73a41531

import Mathlib.Tactic

theorem solution (k x y : Nat) (hxy : x * y = 2 ^ k) (hx : x % 2 = 1) : x = 1 := by
  have hd : x ∣ 2 ^ k := ⟨y, hxy.symm⟩
  have h2 : Nat.Coprime 2 x := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  have hc : Nat.Coprime x (2 ^ k) := (Nat.Coprime.pow_left k h2).symm
  exact Nat.Coprime.eq_one_of_dvd hc hd
