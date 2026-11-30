-- Prove2me | solution 1 for AvramDividend.Classical.capped_hjb_integrated_drift_dividend_residual_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-23T22:47:46.257455+00:00
-- url     : https://prove2.me/submissions/c267852c-7c0e-478f-83d1-0723ad5be74f

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Theorems.hex_6a.hex_37.Thm_AvramDividend_Classical_hjb_component_inequalities

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

/-- The HJB generator budget and marginal dividend budget have nonpositive
    total integral, even for a singular dividend Stieltjes measure. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧
        max (X.generator w y - q * w y) (1 - deriv w y) = 0)
    (μtime μdiv : Measure ℝ) (u : ℝ → ℝ) (A : Set ℝ)
    (hA : MeasurableSet A)
    (hregion : ∀ t ∈ A, 0 < u t ∧ ENNReal.ofReal (u t) < C)
    (hTime : IntegrableOn (fun t : ℝ =>
      Real.exp (-(q * t)) * (X.generator w (u t) - q * w (u t))) A μtime)
    (hDiv : IntegrableOn (fun t : ℝ =>
      Real.exp (-(q * t)) * (1 - deriv w (u t))) A μdiv) :
    (∫ t in A, Real.exp (-(q * t)) *
        (X.generator w (u t) - q * w (u t)) ∂μtime) +
      (∫ t in A, Real.exp (-(q * t)) *
        (1 - deriv w (u t)) ∂μdiv) ≤ 0 := by
  have hgen : (∫ t in A, Real.exp (-(q * t)) *
        (X.generator w (u t) - q * w (u t)) ∂μtime) ≤ 0 := by
    apply MeasureTheory.integral_nonpos_of_ae
    filter_upwards [MeasureTheory.ae_restrict_mem hA] with t ht
    obtain ⟨ht0, htC⟩ := hregion t ht
    obtain ⟨_, hg, _⟩ :=
      hjb_component_inequalities X q w C hw_hjb (u t) ht0 htC
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
      hg
  have hdiv : (∫ t in A, Real.exp (-(q * t)) *
        (1 - deriv w (u t)) ∂μdiv) ≤ 0 := by
    apply MeasureTheory.integral_nonpos_of_ae
    filter_upwards [MeasureTheory.ae_restrict_mem hA] with t ht
    obtain ⟨ht0, htC⟩ := hregion t ht
    obtain ⟨_, _, hg⟩ :=
      hjb_component_inequalities X q w C hw_hjb (u t) ht0 htC
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
      (sub_nonpos.mpr hg)
  exact add_nonpos hgen hdiv
