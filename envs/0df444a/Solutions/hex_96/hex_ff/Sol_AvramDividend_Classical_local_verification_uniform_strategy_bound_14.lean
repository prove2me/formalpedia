-- Prove2me | solution 14 for AvramDividend.Classical.local_verification_uniform_strategy_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-05T17:18:38.406326+00:00
-- url     : https://prove2.me/submissions/5f82c0d1-22e3-4953-a3d1-e99f31875556

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_dc.hex_93.Thm_AvramDividend_Classical_dividendValue_le_of_uniform_truncated_bounds
import Theorems.hex_db.hex_3e.Thm_AvramDividend_Classical_avram_sweep18_original_uniform_HJB_stopping_criteria
import Theorems.hex_ef.hex_7e.Thm_AvramDividend_Classical_admissible_cap_truncated_bv_stochastic_core_positive_cap
import Theorems.hex_42.hex_9e.Thm_AvramDividend_Classical_admissible_cap_truncated_ubv_stochastic_core_corrected
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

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
  obtain ⟨hwGen, hwGrad, hwNonneg, hwJump⟩ :=
    avram_sweep18_original_uniform_HJB_stopping_criteria
      X q w C hC hw_cont hw0 hw_smooth hw_hjb x hx hxC D hD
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
