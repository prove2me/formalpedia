-- Prove2me | solution 1 for GaussianSobolev.stdMollifier_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:16:06.141897+00:00
-- url     : https://prove2.me/submissions/ea76a5a0-4afb-4d64-ae8f-3a2d535f1919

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
import Theorems.hex_cb.hex_55.Thm_GaussianSobolev_stdMollifier_support

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution : HasCompactSupport stdMollifier := by
  rw [hasCompactSupport_def]
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := -1) (b := 1)) isClosed_closure
  calc closure (Function.support stdMollifier)
      ⊆ closure (Set.Ioo (-1) 1) := closure_mono stdMollifier_support
    _ = Set.Icc (-1) 1 := closure_Ioo (ne_of_lt (neg_lt_self one_pos))
end GaussianSobolev
