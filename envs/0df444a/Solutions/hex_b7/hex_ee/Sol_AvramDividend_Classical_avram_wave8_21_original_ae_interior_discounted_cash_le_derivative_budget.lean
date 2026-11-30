-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave8_21_original_ae_interior_discounted_cash_le_derivative_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-02T23:45:59.888173+00:00
-- url     : https://prove2.me/submissions/9638d9d9-f785-4a56-9aae-b386f50deb40

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
noncomputable section

/-- Actual Stieltjes discounted cash is derivative-bounded under payout-measure-a.e. interiority. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (q : ℝ) (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw_grad : ∀ y : ℝ, 0 < y →
      ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (ω : Ω) (A : Set ℝ) (hA : MeasurableSet A)
    (hregion : ∀ᵐ t ∂(dividendMeasure D ω).restrict A,
      0 < riskProcess X x D t.toNNReal ω ∧
      ENNReal.ofReal (riskProcess X x D t.toNNReal ω) < C)
    (hCash : IntegrableOn (fun t : ℝ => Real.exp (-(q * t)))
      A (dividendMeasure D ω))
    (hDeriv : IntegrableOn
      (fun t : ℝ => Real.exp (-(q * t)) *
        deriv w (riskProcess X x D t.toNNReal ω))
      A (dividendMeasure D ω)) :
    (∫ t in A, Real.exp (-(q * t)) ∂(dividendMeasure D ω)) ≤
      (∫ t in A, Real.exp (-(q * t)) *
        deriv w (riskProcess X x D t.toNNReal ω)
        ∂(dividendMeasure D ω)) := by
  apply integral_mono_ae hCash hDeriv
  filter_upwards [hregion] with t ht
  have hgrad : 1 ≤ deriv w (riskProcess X x D t.toNNReal ω) :=
    hw_grad (riskProcess X x D t.toNNReal ω) ht.1 ht.2
  have hpositive : 0 ≤ Real.exp (-(q * t)) :=
    le_of_lt (Real.exp_pos (-(q * t)))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hgrad hpositive
