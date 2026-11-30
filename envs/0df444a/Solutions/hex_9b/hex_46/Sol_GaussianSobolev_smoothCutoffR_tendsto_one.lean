-- Prove2me | solution 1 for GaussianSobolev.smoothCutoffR_tendsto_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:19:37.673301+00:00
-- url     : https://prove2.me/submissions/4b13b529-c133-4c3a-a7ff-a0f5e711852c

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
import Theorems.hex_c1.hex_17.Thm_GaussianSobolev_smoothCutoffR_eq_one_of_norm_le

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution (x : E n) :
    Filter.Tendsto (fun R => smoothCutoffR R x) Filter.atTop (nhds 1) := by
  -- For R > ‖x‖ + 1, smoothCutoffR R x = 1 (eventually constant)
  apply tendsto_atTop_of_eventually_const (i₀ := ‖x‖ + 1)
  intro R hR
  have hR_pos : 0 < R := by
    calc 0 < ‖x‖ + 1 := by positivity
      _ ≤ R := hR
  have hxR : ‖x‖ < R := by linarith
  exact smoothCutoffR_eq_one_of_norm_le hR_pos (le_of_lt hxR)
end GaussianSobolev
