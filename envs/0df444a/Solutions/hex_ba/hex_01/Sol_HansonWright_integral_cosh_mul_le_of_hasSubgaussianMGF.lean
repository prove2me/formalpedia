-- Prove2me | solution 1 for HansonWright.integral_cosh_mul_le_of_hasSubgaussianMGF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:58:48.807881+00:00
-- url     : https://prove2.me/submissions/995d44f0-a819-49c0-bfb8-66fbab6bdef1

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
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) (t : ℝ) :
    ∫ ω, cosh (t * X ω) ∂μ ≤ exp ((c : ℝ) * t ^ 2 / 2) := by
  have hint_pos : Integrable (fun ω => exp (t * X ω)) μ :=
    h.integrable_exp_mul t
  have hint_neg : Integrable (fun ω => exp (-(t * X ω))) μ := by
    convert h.integrable_exp_mul (-t) using 1
    ext ω
    ring_nf
  have h_eq :
      ∫ ω, cosh (t * X ω) ∂μ =
        (mgf X μ t + mgf X μ (-t)) / 2 := by
    calc ∫ ω, cosh (t * X ω) ∂μ
        = ∫ ω, (exp (t * X ω) + exp (-(t * X ω))) / 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards with ω
          rw [Real.cosh_eq]
      _ = (∫ ω, exp (t * X ω) + exp (-(t * X ω)) ∂μ) / 2 := by
          rw [integral_div]
      _ = (mgf X μ t + mgf X μ (-t)) / 2 := by
          rw [integral_add hint_pos hint_neg]
          simp [mgf]
  rw [h_eq]
  have hpos_le : mgf X μ t ≤ exp ((c : ℝ) * t ^ 2 / 2) :=
    h.mgf_le t
  have hneg_le : mgf X μ (-t) ≤ exp ((c : ℝ) * t ^ 2 / 2) := by
    simpa [sq] using h.mgf_le (-t)
  nlinarith [hpos_le, hneg_le]
end HansonWright
