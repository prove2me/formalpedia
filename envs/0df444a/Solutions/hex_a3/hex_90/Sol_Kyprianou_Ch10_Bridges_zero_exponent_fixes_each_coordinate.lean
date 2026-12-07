-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.zero_exponent_fixes_each_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:11:56.529719+00:00
-- url     : https://prove2.me/submissions/58754bee-340d-40d6-a10c-8d51a33c1d9e

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

private theorem nonneg_two_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f) (hn : ∀ w, 0 ≤ f w)
    (h1 : (∫⁻ w, ENNReal.ofReal (f w) ∂μ) = 1)
    (h2 : (∫⁻ w, ENNReal.ofReal (f w ^ 2) ∂μ) = 1) : ∀ᵐ w ∂μ, f w = 1 := by
  have hi : Integrable f μ := (lintegral_ofReal_ne_top_iff_integrable
    hf.aestronglyMeasurable (Eventually.of_forall hn)).mp (by rw [h1]; exact ENNReal.one_ne_top)
  have hi2 : Integrable (fun w => f w ^ 2) μ := (lintegral_ofReal_ne_top_iff_integrable
    (hf.pow_const 2).aestronglyMeasurable (Eventually.of_forall (fun _ => sq_nonneg _))).mp
      (by rw [h2]; exact ENNReal.one_ne_top)
  have hf1 : (∫ w, f w ∂μ) = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)
    rw [h1] at h
    exact (ENNReal.ofReal_eq_one.mp h)
  have hf2 : (∫ w, f w ^ 2 ∂μ) = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall (fun _ => sq_nonneg _))
    rw [h2] at h
    exact (ENNReal.ofReal_eq_one.mp h)
  have hg : (fun w => (f w - 1)^2) = fun w => f w ^ 2 - 2 * f w + 1 := by funext w; ring
  have hgi : Integrable (fun w => (f w - 1)^2) μ := by
    rw [hg]
    exact (hi2.sub (hi.const_mul 2)).add (integrable_const 1)
  have hg0 : (∫ w, (f w - 1)^2 ∂μ) = 0 := by
    rw [hg]
    have hadd := integral_add (hi2.sub (hi.const_mul 2)) (integrable_const (μ := μ) (1 : ℝ))
    simp only [Pi.sub_apply] at hadd
    have hsub := integral_sub hi2 (hi.const_mul 2)
    rw [hadd,hsub,integral_const_mul,hf1,hf2]
    norm_num
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun w => sq_nonneg (f w - 1))) hgi).mp hg0
  filter_upwards [he] with w hw
  change (f w - 1)^2 = 0 at hw
  by_contra hne
  exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)).ne' hw

theorem solution {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (h0 : ∀ θ : Time, Mechanism.psi T θ = 0)
    (x : ℝ) (t : Time) : ∀ᵐ w ∂X.law x, X.path t w = x := by
  letI := X.probability x
  let f := fun w => Real.exp (-(X.path t w - x))
  have hf : Measurable f := by
    dsimp [f]
    exact Real.continuous_exp.measurable.comp (((X.coordinate_measurable t).sub measurable_const).neg)
  have h1 := hL x t 1
  have h2 := hL x t 2
  simp only [ENNReal.coe_lt_top,if_true,h0,mul_zero,Real.exp_zero,ENNReal.ofReal_one,
    NNReal.coe_one,one_mul] at h1 h2
  have he : (∫⁻ w, ENNReal.ofReal (f w ^ 2) ∂X.law x) = 1 := by
    convert h2 using 2
    funext w
    congr 1
    dsimp [f]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have h := nonneg_two_moments (X.law x) f hf (fun _ => (Real.exp_pos _).le) h1 he
  filter_upwards [h] with w hw
  change Real.exp (-(X.path t w - x)) = 1 at hw
  rw [← Real.exp_zero] at hw
  exact sub_eq_zero.mp (neg_eq_zero.mp (Real.exp_injective hw))
