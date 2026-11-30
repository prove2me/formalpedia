-- Prove2me | solution 13 for AvramDividend.Classical.local_verification_uniform_strategy_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-05T16:49:11.428622+00:00
-- url     : https://prove2.me/submissions/978ef550-f4fd-4238-a007-8ae30f5e392c

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_dc.hex_93.Thm_AvramDividend_Classical_dividendValue_le_of_uniform_truncated_bounds
import Theorems.hex_cf.hex_c9.Thm_AvramDividend_Classical_local_verification_hjb_implies_components
import Theorems.hex_15.hex_c0.Thm_AvramDividend_Classical_capped_riskProcess_range_before_ruin_including_zero
import Theorems.hex_67.hex_4c.Thm_AvramDividend_Classical_hjb_candidate_ge_capital
import Theorems.hex_1f.hex_ba.Thm_AvramDividend_Classical_avram_p3_g2_original_zero_or_strict_preruin_C1_canonical_hjump_without_standing
import Theorems.hex_ef.hex_7e.Thm_AvramDividend_Classical_admissible_cap_truncated_bv_stochastic_core_positive_cap
import Theorems.hex_42.hex_9e.Thm_AvramDividend_Classical_admissible_cap_truncated_ubv_stochastic_core_corrected

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

/-! Direct original full-value verification from BV and UBV stochastic cores. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hC : 0 < C) (hw_cont : ContinuousOn w (Ici 0))
    (hw0 : 0 ≤ w 0) (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth :
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 w
        {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) ∧
      (X.BoundedVariation → ContDiffOn ℝ 1 w
        {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}))
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧
        max (X.generator w y - q * w y) (1 - deriv w y) = 0)
    (x : ℝ) (hx : 0 ≤ x) (hxC : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) :
    dividendValue X q x D ≤ ENNReal.ofReal (w x) := by
  have hwParts := local_verification_hjb_implies_components X q w C hw_hjb
  have hwGen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0 := by
    intro y hy hyC
    exact ⟨(hwParts y hy hyC).1, (hwParts y hy hyC).2.1⟩
  have hwGrad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      1 ≤ deriv w y := by
    intro y hy hyC
    exact (hwParts y hy hyC).2.2
  have hwC1 : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C} := by
    by_cases hBV : X.BoundedVariation
    · exact hw_smooth.2 hBV
    · exact (hw_smooth.1 hBV).of_le (by norm_num)
  have hwNonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω) := by
    intro ω t _ hBefore
    have hRange := capped_riskProcess_range_before_ruin_including_zero
      X x hx C hxC D hD ω t hBefore
    exact le_trans hRange.1
      (hjb_candidate_ge_capital X q w C hw_cont hw0
        hw_smooth hw_hjb (riskProcess X x D t ω) hRange.1 hRange.2)
  have hwJump :=
    avram_p3_g2_original_zero_or_strict_preruin_C1_canonical_hjump_without_standing
      X C hC w hw_cont hwC1 hwGrad x hxC D hD
  apply dividendValue_le_of_uniform_truncated_bounds
    X q x D hD.1 (ENNReal.ofReal (w x))
  intro n
  by_cases hBV : X.BoundedVariation
  · exact admissible_cap_truncated_bv_stochastic_core_positive_cap
      X hX hBV q hq w C hC hw_cont hw0 hw_neg
      (hw_smooth.2 hBV) hwGen hwGrad x hx hxC
      D hD hwNonneg hwJump (n : ℝ) (by positivity)
  · exact admissible_cap_truncated_ubv_stochastic_core_corrected
      X hX hBV q hq w C hw0 hw_cont hw_neg
      (hw_smooth.1 hBV) hwGen hwGrad x hxC
      D hD hwNonneg hwJump (n : ℝ) (by positivity)
