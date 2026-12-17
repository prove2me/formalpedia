-- Prove2me | solution 1 for WastefulSignaling.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T16:51:13.509512+00:00
-- url     : https://prove2.me/submissions/cd2eab66-1564-44a1-92b8-4adf8a5cb5d3

import Mathlib
import Theorems.hex_f5.hex_77.Thm_WastefulSignaling_equation_6
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative
import Definitions.hex_92.hex_f1.Def_WastefulSignaling_Isoelastic

open scoped ENNReal
open WastefulSignaling

theorem solution (θbar : ℝ≥0∞) :
    (∀ (B : ℝ → ℝ) (S : ℝ → ℝ≥0∞) (s₁ s₂ : ℝ) (D₁ D₂ A₁ A₂ : ℝ → ℝ),
      IsMultiplicativeEnv θbar s₁ B D₁ S → IsMultiplicativeEnv θbar s₂ B D₂ S →
      IsSeparatingEqPure θbar (fun t => s₁ * B t) (mulCost D₁ S) A₁ →
      IsSeparatingEqPure θbar (fun t => s₂ * B t) (mulCost D₂ S) A₂ →
      ∀ θ ∈ posTypes θbar,
        waste (fun t => s₁ * B t) (mulCost D₁ S) A₁ θ =
          waste (fun t => s₂ * B t) (mulCost D₂ S) A₂ θ) ∧
    (∀ (β σ s : ℝ) (D A : ℝ → ℝ), 0 < β → 0 < σ →
      IsMultiplicativeEnv θbar s (fun t => t ^ β) D (isoStrain σ) →
      IsSeparatingEqPure θbar (fun t => s * t ^ β) (mulCost D (isoStrain σ)) A →
      ∀ θ ∈ posTypes θbar,
        waste (fun t => s * t ^ β) (mulCost D (isoStrain σ)) A θ = β / (β + σ)) := by
  constructor
  · intro B S s₁ s₂ D₁ D₂ A₁ A₂ e₁ e₂ a₁ a₂ θ ht
    exact (equation_6 _ _ _ _ _ e₁ _ a₁ _ ht).2.2.trans
      (equation_6 _ _ _ _ _ e₂ _ a₂ _ ht).2.2.symm
  · intro β σ s D A hb hs e a θ ht
    have hp : 0 < θ := ht.1
    rw [(equation_6 _ _ _ _ _ e _ a _ ht).2.2]
    have strain (x : ℝ) (hx : 0 < x) : (isoStrain σ x).toReal = x ^ (-σ) := by
      simp [isoStrain, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hx.le]
    have hi : (∫ t in (0 : ℝ)..θ, deriv (fun x : ℝ => x ^ β) t / (isoStrain σ t).toReal) =
        ∫ t in (0 : ℝ)..θ, β * t ^ (β + σ - 1) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hp.le
      intro t h
      dsimp
      rw [Real.deriv_rpow_const, strain t h.1, mul_div_assoc, ← Real.rpow_sub h.1]
      ring_nf
    rw [hi, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < β + σ - 1)),
      sub_add_cancel, Real.zero_rpow (by positivity : β + σ ≠ 0), sub_zero, strain θ hp,
      Real.rpow_add hp, Real.rpow_neg hp.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hp β), ne_of_gt (Real.rpow_pos_of_pos hp σ)]
