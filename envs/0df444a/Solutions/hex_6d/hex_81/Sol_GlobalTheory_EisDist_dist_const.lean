-- Prove2me | solution 1 for GlobalTheory.EisDist.dist_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:29.963929+00:00
-- url     : https://prove2.me/submissions/71ed5297-289a-48db-b0a8-3a8d4699c32b

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
import Theorems.hex_12.hex_55.Thm_GlobalTheory_EisDist_dist_raabe
import Theorems.hex_9c.hex_ab.Thm_GlobalTheory_EisDist_dist_frc_perm
import Theorems.hex_fb.hex_aa.Thm_GlobalTheory_EisDist_dist_sel
import Theorems.hex_ee.hex_ab.Thm_GlobalTheory_EisDist_dist_roots
import Theorems.hex_81.hex_3a.Thm_GlobalTheory_EisDist_dist_half

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist
namespace GlobalTheory.EisDist
theorem _root_.solution (p M j : ℕ) (hp : 0 < p) {K : Type} [Field K] [CharZero K] (ζ : K)
    (hζ : IsPrimitiveRoot ζ (p * M)) (hM : 0 < M) (a₁ a₂ : ℤ)
    (hx : ¬ ((M : ℤ) ∣ a₁ ∧ (M : ℤ) ∣ a₂)) :
    ∑ i₁ ∈ range p, ∑ i₂ ∈ range p, const0 j (p * M) ζ (a₁ + M * i₁) (a₂ + M * i₂) =
      (p : K) ^ ((2 : ℤ) - j) * const0 j M (ζ ^ p) a₁ a₂ := by
  have hpK : (p : K) ≠ 0 := by exact_mod_cast hp.ne'
  by_cases hj : j = 1
  · subst hj
    simp only [const0, ↓reduceIte]
    have hp1 : (p : K) ^ ((2 : ℤ) - ((1 : ℕ) : ℤ)) = p := by norm_num
    rw [hp1]
    by_cases hM1 : (M : ℤ) ∣ a₁
    · rw [if_pos hM1]
      have hM2 : ¬ (M : ℤ) ∣ a₂ := fun h => hx ⟨hM1, h⟩
      have hrow : ∀ i₁ ∈ range p, ∑ i₂ ∈ range p,
          (if ((p * M : ℕ) : ℤ) ∣ a₁ + M * i₁ then
            (1 / 2 : K) * (1 + ζ ^ (a₂ + M * i₂)) / (1 - ζ ^ (a₂ + M * i₂))
          else (((1 / 2 - frc (p * M) (a₁ + M * i₁) : ℚ)) : K)) =
          (p : K) * ((1 / 2 : K) - ((frc (p * M) (a₁ + M * i₁) : ℚ) : K)) +
            (if (0 : ℤ) ≡ a₁ + M * i₁ [ZMOD ((p * M : ℕ) : ℤ)] then
              (p : K) * ((1 / 2 : K) * (1 + (ζ ^ p) ^ a₂) / (1 - (ζ ^ p) ^ a₂)) - (p : K) * (1 / 2)
            else 0) := by
        intro i₁ _
        by_cases hd : ((p * M : ℕ) : ℤ) ∣ a₁ + M * i₁
        · have h0 : (0 : ℤ) ≡ a₁ + M * i₁ [ZMOD ((p * M : ℕ) : ℤ)] :=
            (Int.modEq_zero_iff_dvd.mpr hd).symm
          have hf : frc (p * M) (a₁ + M * i₁) = 0 := by
            simp only [frc, Int.emod_eq_zero_of_dvd hd, Int.cast_zero, zero_div]
          rw [if_pos h0, hf]
          simp only [if_pos hd]
          rw [dist_roots p M ζ hζ hp hM a₂ hM2]
          push_cast
          ring
        · have h0 : ¬ (0 : ℤ) ≡ a₁ + M * i₁ [ZMOD ((p * M : ℕ) : ℤ)] :=
            fun h => hd (Int.modEq_zero_iff_dvd.mp h.symm)
          rw [if_neg h0]
          simp only [if_neg hd, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      refine (Finset.sum_congr rfl hrow).trans ?_
      rw [Finset.sum_add_distrib, dist_sel p M hp hM 0 a₁,
        if_pos ((Int.modEq_zero_iff_dvd.mpr hM1).symm), ← Finset.mul_sum]
      have hhalf : ∑ i₁ ∈ range p, ((1 / 2 : K) - ((frc (p * M) (a₁ + M * i₁) : ℚ) : K)) = 1 / 2 := by
        have h := congrArg (Rat.cast : ℚ → K) (dist_half p M hp hM a₁)
        have hf0 : frc M a₁ = 0 := by simp only [frc, Int.emod_eq_zero_of_dvd hM1, Int.cast_zero, zero_div]
        rw [hf0, sub_zero] at h
        push_cast at h
        exact h
      rw [hhalf]
      ring
    · rw [if_neg hM1]
      have hrow : ∀ i₁ ∈ range p, ∑ i₂ ∈ range p,
          (if ((p * M : ℕ) : ℤ) ∣ a₁ + M * i₁ then
            (1 / 2 : K) * (1 + ζ ^ (a₂ + M * i₂)) / (1 - ζ ^ (a₂ + M * i₂))
          else (((1 / 2 - frc (p * M) (a₁ + M * i₁) : ℚ)) : K)) =
          (p : K) * (((1 / 2 - frc (p * M) (a₁ + M * i₁) : ℚ)) : K) := by
        intro i₁ _
        have hd : ¬ ((p * M : ℕ) : ℤ) ∣ a₁ + M * i₁ := fun h => hM1 (by
          have h' : (M : ℤ) ∣ a₁ + M * i₁ := Dvd.dvd.trans ⟨p, by push_cast; ring⟩ h
          exact (dvd_add_left (dvd_mul_right (M : ℤ) (i₁ : ℤ))).mp h')
        simp only [if_neg hd, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine (Finset.sum_congr rfl hrow).trans ?_
      rw [← Finset.mul_sum, ← Rat.cast_sum, dist_half p M hp hM a₁]
  · simp only [const0, if_neg hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have h1 := dist_frc_perm p M hp hM a₁
      (fun x : ℚ => -((((Polynomial.bernoulli j).eval x / j : ℚ)) : K))
    rw [h1]
    have h2 := dist_raabe p hp j (frc M a₁)
    have h3 : ∑ k ∈ range p, -((((Polynomial.bernoulli j).eval ((frc M a₁ + k) / p) / j : ℚ)) : K) =
        -(((((p : ℚ) ^ ((1 : ℤ) - j) * (Polynomial.bernoulli j).eval (frc M a₁)) / j : ℚ)) : K) := by
      rw [← h2]
      push_cast
      rw [Finset.sum_neg_distrib, Finset.sum_div]
    have hzp : (p : K) ^ ((2 : ℤ) - j) = p * (p : K) ^ ((1 : ℤ) - j) := by
      rw [← zpow_one_add₀ hpK]
      congr 1
      ring
    rw [h3, hzp]
    push_cast
    ring
end GlobalTheory.EisDist
