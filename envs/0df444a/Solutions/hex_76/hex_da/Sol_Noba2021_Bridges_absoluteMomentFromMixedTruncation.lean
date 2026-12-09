-- Prove2me | solution 1 for Noba2021.Bridges.absoluteMomentFromMixedTruncation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:17:52.089868+00:00
-- url     : https://prove2.me/submissions/31e247be-0031-4a29-805c-37b7404f86fe

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (M α : ℝ) (hM : 0≤M) (hα : 0<α)
    (h : (∫⁻ z, ENNReal.ofReal (min (z^2) |z|) ∂μ)≤ENNReal.ofReal M) :
    Integrable (fun z : ℝ => z) μ ∧
      (∫ z, |z| ∂μ)≤α+(1+α⁻¹)*M := by
  let G (z : ℝ) := min (z^2) |z|
  have hg (z : ℝ) : 0≤G z := le_min (sq_nonneg _) (abs_nonneg _)
  have hGi : Integrable G μ :=
    ⟨((measurable_id.pow_const 2).min measurable_abs).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg)).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  have H (z : ℝ) : |z|≤α+(1+α⁻¹)*G z := by
    rcases le_or_gt |z| α with hz|hz
    · exact hz.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hg z)))
    · have h₀ : |z|≤z^2/α := by
        apply (le_div_iff₀ hα).mpr
        have h := mul_le_mul_of_nonneg_left hz.le (abs_nonneg z)
        simpa [← mul_pow,← sq,abs_mul,sq_abs] using h
      have h₁ : |z|≤(1+α⁻¹)*G z := by
        unfold G
        rcases le_or_gt (z^2) |z| with h|h
        · rw [min_eq_left h]
          rw [div_eq_mul_inv] at h₀
          nlinarith [sq_nonneg z]
        · rw [min_eq_right h.le,add_mul,one_mul]
          exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hα.le) (abs_nonneg _))
      exact h₁.trans (le_add_of_nonneg_left hα.le)
  have hDom : Integrable (fun z => α+(1+α⁻¹)*G z) μ :=
    (integrable_const _).add (hGi.const_mul _)
  have hI : Integrable (fun z : ℝ => z) μ :=
    hDom.mono' measurable_id.aestronglyMeasurable (Eventually.of_forall
      (fun z => by simpa only [Real.norm_eq_abs] using H z))
  have hG : (∫ z, G z ∂μ)≤M := by
    apply (ENNReal.ofReal_le_ofReal_iff hM).mp
    rw [ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall hg)]
    exact h
  refine ⟨hI,?_⟩
  have hInt := integral_mono hI.abs hDom H
  have hFin := integral_add (f := fun _ : ℝ => α) (g := fun z => (1+α⁻¹)*G z)
    (integrable_const α) (hGi.const_mul (1+α⁻¹))
  change (∫ z, α+(1+α⁻¹)*G z ∂μ)=(∫ _ : ℝ, α ∂μ)+∫ z, (1+α⁻¹)*G z ∂μ at hFin
  rw [hFin,integral_const,probReal_univ,one_smul,integral_const_mul] at hInt
  exact hInt.trans (add_le_add_right (mul_le_mul_of_nonneg_left hG (by positivity)) _)
