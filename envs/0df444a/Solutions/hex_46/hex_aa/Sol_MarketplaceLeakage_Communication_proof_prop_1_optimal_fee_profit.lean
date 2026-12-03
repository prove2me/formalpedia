-- Prove2me | solution 1 for MarketplaceLeakage.Communication.proof_prop_1_optimal_fee_profit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:05:06.859414+00:00
-- url     : https://prove2.me/submissions/4918c345-eb7e-4ae5-88b7-6f5608e2701a

import Mathlib
import Definitions.hex_87.hex_e0.Def_MarketplaceLeakage_Communication_uniformFeeProfit
import Definitions.hex_6a.hex_f7.Def_MarketplaceLeakage_Communication_piStarUniform

set_option autoImplicit false
open MarketplaceLeakage.Communication

theorem solution {v c μ : ℝ} (hμ : 0 < μ) (hcv : c < v) :
    ((∀ f : ℝ, f * (1 - f / (2 * μ)) ≤ μ * (1 - μ / (2 * μ))) ∧
        (∀ f : ℝ, f * (1 - f / (2 * μ)) = μ * (1 - μ / (2 * μ)) → f = μ) ∧ μ < 2 * μ) ∧
      IsGreatest (uniformFeeProfit μ '' Set.Iic (v - c)) (piStarUniform v c μ) ∧
      uniformFeeProfit μ (min μ (v - c)) = piStarUniform v c μ ∧
      ∀ f : ℝ, f ≤ v - c → uniformFeeProfit μ f = piStarUniform v c μ → f = min μ (v - c) := by
  have hden : 0 < 2 * μ := by positivity
  have hμne : μ ≠ 0 := ne_of_gt hμ
  have hscale (f : ℝ) :
      (2 * μ) * (f * (1 - f / (2 * μ))) = 2 * μ * f - f ^ 2 := by
    field_simp [hμne]
    <;> ring
  have hat : μ * (1 - μ / (2 * μ)) = μ / 2 := by
    field_simp [hμne]
    <;> ring
  have hquad_le (f : ℝ) :
      f * (1 - f / (2 * μ)) ≤ μ * (1 - μ / (2 * μ)) := by
    apply (mul_le_mul_iff_right₀ hden).mp
    nlinarith [hscale f, hscale μ, sq_nonneg (f - μ)]
  have hquad_unique (f : ℝ)
      (hf : f * (1 - f / (2 * μ)) = μ * (1 - μ / (2 * μ))) : f = μ := by
    have hm := congrArg (fun z : ℝ => (2 * μ) * z) hf
    have hs : (f - μ) ^ 2 = 0 := by nlinarith [hscale f, hscale μ]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have hconstrained :
      (uniformFeeProfit μ (min μ (v - c)) = piStarUniform v c μ) ∧
      (∀ f : ℝ, f ≤ v - c → uniformFeeProfit μ f ≤ piStarUniform v c μ) ∧
      (∀ f : ℝ, f ≤ v - c → uniformFeeProfit μ f = piStarUniform v c μ →
        f = min μ (v - c)) := by
    by_cases hle : μ ≤ v - c
    · simp only [piStarUniform, if_pos hle, min_eq_left hle]
      have hop : uniformFeeProfit μ μ = μ / 2 := by
        rw [uniformFeeProfit, if_neg (show ¬2 * μ ≤ μ by linarith)]
        exact hat
      refine ⟨hop, ?_, ?_⟩
      · intro f hf
        by_cases hf2 : 2 * μ ≤ f
        · simp only [uniformFeeProfit, if_pos hf2]
          positivity
        · simpa only [uniformFeeProfit, if_neg hf2, hat] using hquad_le f
      · intro f hf hp
        by_cases hf2 : 2 * μ ≤ f
        · rw [uniformFeeProfit, if_pos hf2] at hp
          linarith
        · rw [uniformFeeProfit, if_neg hf2] at hp
          exact hquad_unique f (hp.trans hat.symm)
    · have hd : v - c < μ := lt_of_not_ge hle
      have hnot (f : ℝ) (hf : f ≤ v - c) : ¬2 * μ ≤ f := by linarith
      simp only [piStarUniform, if_neg hle, min_eq_right (le_of_lt hd)]
      refine ⟨?_, ?_, ?_⟩
      · rw [uniformFeeProfit, if_neg (hnot (v - c) le_rfl)]
      · intro f hf
        rw [uniformFeeProfit, if_neg (hnot f hf)]
        have hprod : 0 ≤ ((v - c) - f) * (2 * μ - (v - c) - f) := by
          apply mul_nonneg
          · linarith
          · linarith
        apply (mul_le_mul_iff_right₀ hden).mp
        nlinarith [hscale f, hscale (v - c)]
      · intro f hf hp
        rw [uniformFeeProfit, if_neg (hnot f hf)] at hp
        have hm := congrArg (fun z : ℝ => (2 * μ) * z) hp
        have hzero : ((v - c) - f) * (2 * μ - (v - c) - f) = 0 := by
          nlinarith [hscale f, hscale (v - c)]
        have hpos : 0 < 2 * μ - (v - c) - f := by linarith
        have hz : (v - c) - f = 0 :=
          (mul_eq_zero.mp hzero).resolve_right (ne_of_gt hpos)
        linarith
  rcases hconstrained with ⟨hopt, hbound, huniq⟩
  refine ⟨⟨hquad_le, hquad_unique, by linarith⟩, ?_, hopt, huniq⟩
  constructor
  · exact ⟨min μ (v - c), Set.mem_Iic.mpr (min_le_right _ _), hopt⟩
  · rintro y ⟨f, hf, rfl⟩
    exact hbound f (Set.mem_Iic.mp hf)
