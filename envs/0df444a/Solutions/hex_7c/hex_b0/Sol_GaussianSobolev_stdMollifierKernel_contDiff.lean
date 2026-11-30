-- Prove2me | solution 1 for GaussianSobolev.stdMollifierKernel_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:01.932847+00:00
-- url     : https://prove2.me/submissions/8b56f33c-9289-4160-89b6-d42430e6c1b5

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
import Theorems.hex_b1.hex_3e.Thm_GaussianSobolev_stdMollifierKernel_eq_expNegInvGlue

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution : ContDiff ℝ (⊤ : ℕ∞) stdMollifierKernel := by
  have h : stdMollifierKernel = expNegInvGlue ∘ (fun x => 1 - x^2) := by
    ext x; exact stdMollifierKernel_eq_expNegInvGlue x
  rw [h]
  have h_all : ∀ n : ℕ, ContDiff ℝ n (expNegInvGlue ∘ (fun x => 1 - x^2)) := by
    intro n
    apply ContDiff.comp (expNegInvGlue.contDiff (n := n))
    exact contDiff_const.sub (contDiff_id.pow 2)
  exact contDiff_infty.2 h_all
end GaussianSobolev
