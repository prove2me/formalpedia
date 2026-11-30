-- Prove2me | solution 1 for GaussianSobolev.smoothCutoffR_support_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:31.769194+00:00
-- url     : https://prove2.me/submissions/b17b44c1-5320-4922-9e2d-d32a896ef632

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
import Theorems.hex_32.hex_5d.Thm_GaussianSobolev_smoothCutoffR_eq_zero_of_norm_ge

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {R : ℝ} (hR : 0 < R) :
    Function.support (smoothCutoffR R : E n → ℝ) ⊆ Metric.closedBall 0 (2 * R) := by
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  push Not at h
  have : smoothCutoffR R x = 0 := smoothCutoffR_eq_zero_of_norm_ge hR h.le
  simp only [Function.mem_support, this, ne_eq, not_true_eq_false] at hx
end GaussianSobolev
