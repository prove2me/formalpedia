-- Prove2me | solution 1 for GaussianSobolev.stdMollifierEps_eq_zero_of_abs_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:33:02.420394+00:00
-- url     : https://prove2.me/submissions/a536d715-a146-41a8-9bdf-7c7ffc28ea9b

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
import Theorems.hex_58.hex_04.Thm_GaussianSobolev_stdMollifier_eq_zero_outside

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : ε ≤ |x|) :
    stdMollifierEps ε x = 0 := by
  unfold stdMollifierEps
  have h : x / ε ∉ Set.Ioo (-1 : ℝ) 1 := by
    simp only [Set.mem_Ioo, not_and, not_lt]
    intro hleft
    have hx_pos : x > -ε := by
      have h1 : (-1 : ℝ) * ε < x := by
        calc (-1 : ℝ) * ε = -ε := by ring
          _ = (-ε / ε) * ε := by rw [div_mul_cancel₀]; exact ne_of_gt hε
          _ < (x / ε) * ε := by apply mul_lt_mul_of_pos_right; rw [neg_div]; simp [ne_of_gt hε]; exact hleft; exact hε
          _ = x := by rw [div_mul_cancel₀]; exact ne_of_gt hε
      linarith
    have hx_ge : x ≥ ε := by
      rcases abs_cases x with ⟨habs, _⟩ | ⟨habs, hxneg⟩
      · rw [habs] at hx; exact hx
      · rw [habs] at hx; linarith
    have h3 : ε / ε ≤ x / ε := by
      apply div_le_div_of_nonneg_right hx_ge hε.le
    simp only [div_self (ne_of_gt hε)] at h3
    exact h3
  rw [stdMollifier_eq_zero_outside h, mul_zero]
end GaussianSobolev
