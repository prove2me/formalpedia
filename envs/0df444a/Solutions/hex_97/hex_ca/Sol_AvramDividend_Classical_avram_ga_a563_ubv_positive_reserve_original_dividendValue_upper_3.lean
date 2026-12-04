-- Prove2me | solution 3 for AvramDividend.Classical.avram_ga_a563_ubv_positive_reserve_original_dividendValue_upper
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T18:16:52.521692+00:00
-- url     : https://prove2.me/submissions/70043b32-cfd6-4beb-bcf9-463d11cdb2a0

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_13.hex_24.Thm_AvramDividend_Classical_admissible_cap_dividendValue_le_unbounded_variation
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧
        max (X.generator w y - q * w y) (1 - deriv w y) = 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hxpos : 0 < x) :
    dividendValue X q x D ≤ ENNReal.ofReal (w x) := by
  exact AvramDividend.Classical.admissible_cap_dividendValue_le_unbounded_variation X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_hjb x hx hxc D hD
