-- Prove2me | solution 1 for GaussianSobolev.stdMollifierEps_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:16:10.912973+00:00
-- url     : https://prove2.me/submissions/38701ddd-6f01-4370-ae72-1c3c9cae4ee9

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
import Theorems.hex_6e.hex_58.Thm_GaussianSobolev_stdMollifierEps_eq_zero_of_abs_ge

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) :
    Function.support (stdMollifierEps ε) ⊆ Set.Ioo (-ε) ε := by
  intro x hx
  simp only [Function.mem_support] at hx
  by_contra h
  simp only [Set.mem_Ioo, not_and, not_lt] at h
  -- h : -ε < x → ε ≤ x
  -- We need |x| ≥ ε
  have habs : ε ≤ |x| := by
    by_cases hxneg : x < 0
    · -- x < 0, so |x| = -x, and we need ε ≤ -x, i.e., x ≤ -ε
      rw [abs_of_neg hxneg]
      by_contra hc; push Not at hc
      -- hc : -x < ε, i.e., -ε < x
      have : ε ≤ x := h (by linarith)
      linarith
    · -- x ≥ 0, so |x| = x, and h gives ε ≤ x when -ε < x
      push Not at hxneg
      rw [abs_of_nonneg hxneg]
      exact h (by linarith)
  exact hx (stdMollifierEps_eq_zero_of_abs_ge hε habs)
end GaussianSobolev
