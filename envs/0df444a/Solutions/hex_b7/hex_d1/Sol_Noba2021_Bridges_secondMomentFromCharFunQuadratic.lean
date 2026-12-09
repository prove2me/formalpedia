-- Prove2me | solution 1 for Noba2021.Bridges.secondMomentFromCharFunQuadratic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:51:51.419901+00:00
-- url     : https://prove2.me/submissions/04fa6425-cbc7-4921-8730-ee6ed614eac2

import Theorems.hex_c6.hex_b7.Thm_Noba2021_Bridges_cosineSecondMomentLimit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun z : ℝ => z^2) μ) (C : ℝ)
    (h : ∀ᶠ ξ : ℝ in 𝓝[≠] (0:ℝ), ‖1-charFun μ ξ‖ ≤ C*ξ^2) :
    (∫ z, z^2 ∂μ) ≤ 2*C := by
  have H := Noba2021.Bridges.cosineSecondMomentLimit μ h2
  have hp (ξ : ℝ) : (1-charFun μ ξ).re = ∫ z, 1-Real.cos (ξ*z) ∂μ := by
    let A (z : ℝ) := Complex.exp ((↑(ξ*z):ℂ)*Complex.I)
    have hA : Integrable A μ := by
      apply Integrable.of_bound (by unfold A; fun_prop) 1
      refine Eventually.of_forall (fun z => ?_)
      unfold A
      rw [Complex.norm_exp]
      simp
    have hcos (z : ℝ) : (A z).re = Real.cos (ξ*z) := by
      unfold A
      simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]
    have hAC : Integrable (fun z => Real.cos (ξ*z)) μ :=
      hA.re.congr (Eventually.of_forall hcos)
    have he : charFun μ ξ = ∫ z, A z ∂μ := by
      rw [charFun_apply_real]
      simp only [A,Complex.ofReal_mul]
    have hRe0 : (∫ z, (A z).re ∂μ)=(∫ z, A z ∂μ).re := integral_re hA
    have hRe : (∫ z, A z ∂μ).re = ∫ z, Real.cos (ξ*z) ∂μ :=
      hRe0.symm.trans (integral_congr_ae (Eventually.of_forall hcos))
    have hC := integral_sub (f := fun _ : ℝ => (1:ℝ))
      (g := fun z : ℝ => Real.cos (ξ*z)) (integrable_const _) hAC
    change (∫ z, 1-Real.cos (ξ*z) ∂μ)=_ at hC
    rw [Complex.sub_re,Complex.one_re,he,hRe,hC,integral_const,probReal_univ,one_smul]
  have hB : ∀ᶠ ξ : ℝ in 𝓝[≠] (0:ℝ),
      (∫ z, (1-Real.cos (ξ*z))/ξ^2 ∂μ) ≤ C := by
    filter_upwards [h,self_mem_nhdsWithin] with ξ hξ h0
    rw [integral_div]
    apply (div_le_iff₀ (sq_pos_of_ne_zero h0)).mpr
    rw [← hp]
    exact (Complex.re_le_norm _).trans hξ
  have hh := le_of_tendsto H hB
  linarith
