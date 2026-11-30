-- Prove2me | solution 1 for entropyIntegralENNRealTrunc_mono_K
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:24.560324+00:00
-- url     : https://prove2.me/submissions/f96844b8-03bd-410f-911b-974e04494c2f

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution
    {s : Set A} {D : ℝ} (hD : 0 < D) :
    Monotone (fun K : ℕ => entropyIntegralENNRealTrunc s (D * 2^(-(K:ℤ))) D) := by
  intro K₁ K₂ hK
  unfold entropyIntegralENNRealTrunc
  apply lintegral_mono'
  · apply Measure.restrict_mono
    · -- Ioc δ_{K₁} D ⊆ Ioc δ_{K₂} D when K₁ ≤ K₂ (δ_{K₂} ≤ δ_{K₁})
      intro x hx
      constructor
      · -- δ_{K₂} < x
        calc D * 2 ^ (-(K₂ : ℤ)) ≤ D * 2 ^ (-(K₁ : ℤ)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hD)
              apply zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2:ℝ))
              simp only [neg_le_neg_iff, Int.ofNat_le]
              exact hK
          _ < x := hx.1
      · exact hx.2
    · exact le_rfl
  · exact fun _ => le_rfl
