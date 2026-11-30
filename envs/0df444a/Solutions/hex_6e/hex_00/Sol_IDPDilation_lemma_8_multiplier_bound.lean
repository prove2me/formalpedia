-- Prove2me | solution 1 for IDPDilation.lemma_8_multiplier_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:37:34.386122+00:00
-- url     : https://prove2.me/submissions/05858c85-ee09-4532-a0cb-6227ca40d276

import Theorems.hex_51.hex_06.Thm_IDPDilation_lcm_Icc_le_sixteen_pow

theorem solution (m Δ : ℕ) :
    0 < Fintype.card (Fin m → (Finset.Icc (-(Δ : ℤ)) Δ)) *
        (Finset.Icc 1 ⌊(Real.sqrt m * (max Δ 1 : ℕ)) ^ m⌋₊).lcm id ∧
      Fintype.card (Fin m → (Finset.Icc (-(Δ : ℤ)) Δ)) *
        (Finset.Icc 1 ⌊(Real.sqrt m * (max Δ 1 : ℕ)) ^ m⌋₊).lcm id ≤
      (2 * Δ + 1) ^ m * 16 ^ ⌊(Real.sqrt m * (max Δ 1 : ℕ)) ^ m⌋₊ := by
  set K := ⌊(Real.sqrt m * (max Δ 1 : ℕ)) ^ m⌋₊
  have hcard : Fintype.card (Fin m → (Finset.Icc (-(Δ : ℤ)) Δ)) = (2 * Δ + 1) ^ m := by
    rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
    congr 1
    omega
  have hpos : 0 < (Finset.Icc 1 K).lcm id := by
    apply Nat.pos_of_ne_zero
    rw [Ne, Finset.lcm_eq_zero_iff]
    simp
  rw [hcard]
  refine ⟨Nat.mul_pos (by positivity) hpos, ?_⟩
  exact Nat.mul_le_mul_left _ (IDPDilation.lcm_Icc_le_sixteen_pow K)
