-- Prove2me | solution 1 for Noba2021.Bridges.cosineCharacteristicKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:45:59.683986+00:00
-- url     : https://prove2.me/submissions/b1a68a10-116f-40e8-a5c0-f960b13e7886

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂μ) =
      ENNReal.ofReal ((1-(charFun μ t).re)/t^2) := by
  let f (z : ℝ) : ℂ := Complex.exp ((t:ℂ)*(z:ℂ)*Complex.I)
  have hc : Continuous f := by fun_prop
  have he (z : ℝ) : (f z).re = Real.cos (t*z) := by
    simp [f,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  have hi : Integrable f μ := by
    refine (integrable_const (1:ℝ)).mono' hc.measurable.aestronglyMeasurable ?_
    exact Eventually.of_forall (fun z => by
      rw [show f z = Complex.exp ((t:ℂ)*(z:ℂ)*Complex.I) from rfl,Complex.norm_exp]
      simp [Complex.mul_re,Complex.mul_im])
  have hr : (charFun μ t).re = ∫ z, Real.cos (t*z) ∂μ := by
    rw [charFun_apply_real]
    have hh := integral_re hi
    change (∫ z, (f z).re ∂μ) = (∫ z, f z ∂μ).re at hh
    change (∫ z, f z ∂μ).re = _
    rw [← hh]
    exact integral_congr_ae (Eventually.of_forall he)
  have hico : Integrable (fun z : ℝ => Real.cos (t*z)) μ :=
    (Complex.reCLM.integrable_comp hi).congr (Eventually.of_forall he)
  have hin : Integrable (fun z : ℝ => (1-Real.cos (t*z))/t^2) μ :=
    ((integrable_const (1:ℝ)).sub hico).div_const _
  have hn : ∀ᵐ z ∂μ, 0 ≤ (1-Real.cos (t*z))/t^2 :=
    Eventually.of_forall (fun z => div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _))
  rw [← ofReal_integral_eq_lintegral_ofReal hin hn,integral_div,
    integral_sub (integrable_const _) hico,hr]
  simp
