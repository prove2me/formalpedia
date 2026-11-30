-- Prove2me | solution 1 for GaussianSobolev.stdMollifier_integral_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:04.134469+00:00
-- url     : https://prove2.me/submissions/f2975abc-7303-4c3a-ac3e-07b4b89dc176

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
import Theorems.hex_86.hex_74.Thm_GaussianSobolev_stdMollifierKernel_integral_pos
import Theorems.hex_58.hex_04.Thm_GaussianSobolev_stdMollifier_eq_zero_outside

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution : ∫ x, stdMollifier x = 1 := by
  -- The integral is just over the support Ioo (-1) 1
  have h_eq : ∫ x, stdMollifier x = ∫ x in Set.Ioo (-1 : ℝ) 1, stdMollifier x := by
    symm
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
    congr 1
    ext x
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · simp only [Set.indicator_apply, hx, ↓reduceIte]
    · simp only [Set.indicator_apply, hx, ↓reduceIte, stdMollifier_eq_zero_outside hx]
  rw [h_eq]
  -- Unfold and rewrite as constant times kernel
  simp only [stdMollifier]
  -- Pull the constant out of the set integral
  rw [MeasureTheory.integral_const_mul]
  -- Now show constant * kernel_integral = 1
  unfold stdMollifierConst
  rw [inv_mul_cancel₀]
  exact ne_of_gt stdMollifierKernel_integral_pos
end GaussianSobolev
