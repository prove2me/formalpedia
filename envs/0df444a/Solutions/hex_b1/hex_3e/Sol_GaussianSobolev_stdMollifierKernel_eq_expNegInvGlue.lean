-- Prove2me | solution 1 for GaussianSobolev.stdMollifierKernel_eq_expNegInvGlue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:35.714267+00:00
-- url     : https://prove2.me/submissions/775d2dac-b612-4ffa-aef8-cc8e983e88a1

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution (x : ℝ) :
    stdMollifierKernel x = expNegInvGlue (1 - x^2) := by
  unfold stdMollifierKernel
  by_cases h : |x| < 1
  · -- When |x| < 1, we have 1 - x² > 0, so expNegInvGlue gives exp(...)
    simp only [h, ↓reduceIte]
    have habs_sq : |x|^2 < 1 := by nlinarith [h, abs_nonneg x]
    have hx2 : x^2 < 1 := by rwa [sq_abs] at habs_sq
    have hpos : 0 < 1 - x^2 := by linarith
    -- expNegInvGlue y = if y ≤ 0 then 0 else exp(-y⁻¹)
    simp only [expNegInvGlue, not_le.mpr hpos, ↓reduceIte]
    congr 1
    field_simp
  · -- When |x| ≥ 1, we have 1 - x² ≤ 0, so expNegInvGlue gives 0
    simp only [h, ↓reduceIte]
    have habs_sq : 1 ≤ |x|^2 := by
      push Not at h
      nlinarith [h, abs_nonneg x]
    have hx2 : 1 ≤ x^2 := by rwa [sq_abs] at habs_sq
    have hnonpos : 1 - x^2 ≤ 0 := by linarith
    exact (expNegInvGlue.zero_of_nonpos hnonpos).symm
end GaussianSobolev
