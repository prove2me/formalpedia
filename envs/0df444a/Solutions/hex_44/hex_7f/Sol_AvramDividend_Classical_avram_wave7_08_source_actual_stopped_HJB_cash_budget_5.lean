-- Prove2me | solution 5 for AvramDividend.Classical.avram_wave7_08_source_actual_stopped_HJB_cash_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:55:36.71955+00:00
-- url     : https://prove2.me/submissions/02df5d66-0a2f-444f-a7e9-de78d2bcb4a1

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_42.hex_9e.Thm_AvramDividend_Classical_admissible_cap_truncated_ubv_stochastic_core_corrected
import Theorems.hex_15.hex_37.Thm_AvramDividend_Classical_paymentTimes_min_ofReal_subset_inter_horizon
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal


set_option autoImplicit false
/-- Restrict the proved A07 cash budget to the requested horizon. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) :
    (∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩
      Iic (((min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) ∂P) ≤
      ENNReal.ofReal (w x) := by
  refine le_trans ?_ (admissible_cap_truncated_ubv_stochastic_core_corrected X hX hBV q hq w C hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x hxc D hD hw_nonneg hjump (n : ℝ) (by positivity))
  apply lintegral_mono
  intro ω
  apply lintegral_mono_set
  intro t ht
  refine ⟨ht.1, ?_⟩
  change t ≤ (n : ℝ)
  have ht' : t ≤ (((min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ) := ht.2
  apply ht'.trans
  have hh : min (ruinTime X x D ω) (n : ℝ≥0∞) ≤ (n : ℝ≥0∞) := min_le_right _ _
  have hh' := ENNReal.toReal_mono (ENNReal.natCast_ne_top n) hh
  change (min (ruinTime X x D ω) (n : ℝ≥0∞)).toReal ≤ (n : ℝ)
  simpa using hh'
