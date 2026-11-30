-- Prove2me | solution 1 for HansonWright.integrable_exp_centered_sq_of_hasSubgaussianMGF_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:04:12.308404+00:00
-- url     : https://prove2.me/submissions/368f3083-e00d-4646-9761-0726dafccdfb

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_21.hex_5c.Thm_HansonWright_integrable_exp_mul_sq_of_hasSubgaussianMGF_of_le
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul

attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ}
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_abs : |θ| * C0 * exp 1 < 1) :
    Integrable (fun ω => exp (θ * (X ω ^ 2 - ∫ ω, X ω ^ 2 ∂μ))) μ := by
  set m : ℝ := ∫ ω, X ω ^ 2 ∂μ with hm_def
  rcases le_total 0 θ with hθ_nonneg | hθ_nonpos
  · have hsmall : θ * C0 * exp 1 < 1 := by
      simpa [abs_of_nonneg hθ_nonneg] using hθ_abs
    have hsq_int :=
      integrable_exp_mul_sq_of_hasSubgaussianMGF_of_le h hθ_nonneg hC0 hc_le hsmall
    convert hsq_int.const_mul (exp (-θ * m)) using 1
    ext ω
    rw [← exp_add]
    rw [hm_def]
    ring_nf
  · set a : ℝ := -θ with ha_def
    have ha_nonneg : 0 ≤ a := by rw [ha_def]; linarith
    have hX2_int : Integrable (fun ω => X ω ^ 2) μ := by
      exact integrable_pow_of_integrable_exp_mul
        (X := X) (t := 1) one_ne_zero
        (by simpa using h.integrable_exp_mul 1)
        (by simpa using h.integrable_exp_mul (-1)) 2
    have hneg_int : Integrable (fun ω => exp (-a * X ω ^ 2)) μ := by
      exact Integrable.of_bound
        ((hX2_int.aemeasurable.const_mul (-a)).exp.aestronglyMeasurable) 1 (by
          filter_upwards with ω
          rw [Real.norm_eq_abs, abs_of_nonneg (exp_nonneg _)]
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha_nonneg) (sq_nonneg (X ω)))
    convert hneg_int.const_mul (exp (a * m)) using 1
    ext ω
    rw [← exp_add]
    rw [hm_def, ha_def]
    ring_nf
end HansonWright
