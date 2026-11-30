-- Prove2me | solution 1 for GaussianSobolev.stdMollifierKernel_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:09:48.924257+00:00
-- url     : https://prove2.me/submissions/6afa34cc-560c-4f3a-939b-30aeccd21b6e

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
theorem _root_.solution (x : ℝ) : stdMollifierKernel x ≤ 1 := by
  unfold stdMollifierKernel
  split_ifs with h
  · rw [Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0)
    have hx2 : x^2 < 1 := by
      have h1 : |x|^2 = x^2 := sq_abs x
      have h2 : |x|^2 < 1 := by
        have habs_nn : 0 ≤ |x| := abs_nonneg x
        calc |x|^2 = |x| * |x| := sq |x|
          _ < 1 * 1 := by nlinarith
          _ = 1 := one_mul 1
      linarith [h1, h2]
    linarith
  · exact zero_le_one
end GaussianSobolev
