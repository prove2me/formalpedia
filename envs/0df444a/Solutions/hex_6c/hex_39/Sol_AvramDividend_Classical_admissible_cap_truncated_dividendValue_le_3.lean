-- Prove2me | solution 3 for AvramDividend.Classical.admissible_cap_truncated_dividendValue_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-23T11:40:26.38146+00:00
-- url     : https://prove2.me/submissions/7fd45096-b4fe-48a9-8aa9-cff39fa46891

import Mathlib.Data.ENNReal.Real
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_e0.hex_68.Thm_AvramDividend_Classical_admissible_cap_truncated_dividendValue_le_bounded_variation
import Theorems.hex_cc.hex_51.Thm_AvramDividend_Classical_admissible_cap_truncated_dividendValue_le_unbounded_variation

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

/-- The common finite-horizon bound follows by splitting on the
    bounded-variation property and specialising branch regularity. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth :
      (¬ X.BoundedVariation →
        ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) ∧
      (X.BoundedVariation →
        ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}))
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧
        max (X.generator w y - q * w y) (1 - deriv w y) = 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T) :
    (∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) ∂P) ≤
      ENNReal.ofReal (w x) := by
  by_cases hb : X.BoundedVariation
  · exact AvramDividend.Classical.admissible_cap_truncated_dividendValue_le_bounded_variation
      X hX hb q hq w C hC hw_cont hw0 hw_neg (hw_smooth.2 hb)
      hw_hjb x hx hxc D hD T hT
  · exact AvramDividend.Classical.admissible_cap_truncated_dividendValue_le_unbounded_variation
      X hX hb q hq w C hC hw_cont hw0 hw_neg (hw_smooth.1 hb)
      hw_hjb x hx hxc D hD T hT
