-- Prove2me | solution 1 for GaussianSobolev.smoothCutoff_eq_one_iff_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:47.880156+00:00
-- url     : https://prove2.me/submissions/b7c4caac-6eae-4390-8265-c7443ba48a9c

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
theorem _root_.solution {x : ℝ} : smoothCutoff x = 1 ↔ |x| ≤ 1 := by
  have h' : (1 : ℝ) ≤ 2 - |x| ↔ |x| ≤ 1 := by
    constructor
    · intro h
      linarith
    · intro h
      have h' : 1 + |x| ≤ 2 := by linarith
      exact (le_sub_iff_add_le).2 h'
  simp [smoothCutoff_eq_smoothTransition, h']
end GaussianSobolev
