-- Prove2me | solution 1 for GaussianSobolev.smoothCutoff_lt_one_of_abs_gt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:52.105428+00:00
-- url     : https://prove2.me/submissions/1e0e463c-7493-42ef-b456-1f6df8f05b71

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
import Theorems.hex_26.hex_9b.Thm_GaussianSobolev_smoothCutoff_eq_smoothTransition

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {x : ℝ} (hx1 : 1 < |x|) :
    smoothCutoff x < 1 := by
  have hlt : 2 - |x| < 1 := by linarith
  simpa [smoothCutoff_eq_smoothTransition] using
    (Real.smoothTransition.lt_one_of_lt_one (x := 2 - |x|) hlt)
end GaussianSobolev
