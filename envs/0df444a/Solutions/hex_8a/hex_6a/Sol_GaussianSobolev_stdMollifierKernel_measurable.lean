-- Prove2me | solution 1 for GaussianSobolev.stdMollifierKernel_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:43.981365+00:00
-- url     : https://prove2.me/submissions/acb4c3e0-8005-49fd-9932-dbf337b2b0b7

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
import Theorems.hex_c9.hex_20.Thm_GaussianSobolev_abs_lt_one_eq_ball

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution : Measurable stdMollifierKernel := by
  unfold stdMollifierKernel
  have h_meas_set : MeasurableSet {x : ℝ | |x| < 1} := by
    rw [abs_lt_one_eq_ball]; exact measurableSet_ball
  refine Measurable.ite h_meas_set ?_ ?_
  · apply Measurable.exp
    apply Measurable.div measurable_const
    exact measurable_const.sub (measurable_id.pow_const 2)
  · exact measurable_const
end GaussianSobolev
