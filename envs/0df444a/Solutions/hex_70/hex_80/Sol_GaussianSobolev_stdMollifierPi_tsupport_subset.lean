-- Prove2me | solution 1 for GaussianSobolev.stdMollifierPi_tsupport_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:33:28.956675+00:00
-- url     : https://prove2.me/submissions/26d0cda7-25cc-45c8-b5f5-66730accf854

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
    tsupport (stdMollifierPi n ε) ⊆ Metric.closedBall (0 : E n) (ε * Real.sqrt n) := by
  -- The tsupport ⊆ closure K where K = closedBall 0 (ε * √n) was used in HasCompactSupport.intro'
  -- Since closedBall is closed, its closure is itself
  intro x hx
  by_contra hx_not_in
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx_not_in
  -- For x with ‖x‖ > ε√n, we show stdMollifierPi n ε = 0 in a neighborhood of x
  -- Hence x ∉ closure(support), i.e., x ∉ tsupport
  have h_zero_nhd : ∀ᶠ y in 𝓝 x, stdMollifierPi n ε y = 0 := by
    -- The set {y | ‖y‖ > ε * √n} is open and contains x
    have h_open : IsOpen {y : E n | ε * Real.sqrt n < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    filter_upwards [h_open.mem_nhds hx_not_in] with y hy
    -- For y with ‖y‖ > ε * √n, use the same pigeonhole argument
    by_cases hn : n = 0
    · subst hn
      simp only [EuclideanSpace.norm_eq, Finset.univ_eq_empty, Finset.sum_empty,
        Real.sqrt_zero, Nat.cast_zero, mul_zero] at hy
      exact absurd hy (lt_irrefl _)
    · have hexists : ∃ i : Fin n, ε ≤ |y i| := by
        by_contra h
        push Not at h
        have hbound : ‖y‖^2 ≤ n * ε^2 := by
          have hnorm_sq : ‖y‖^2 = ∑ i : Fin n, ‖y i‖^2 := EuclideanSpace.norm_sq_eq y
          rw [hnorm_sq]
          calc ∑ i : Fin n, ‖y i‖^2
              ≤ ∑ i : Fin n, ε^2 := Finset.sum_le_sum (fun i _ => by
                  have hi := h i
                  simp only [Real.norm_eq_abs]
                  exact (sq_le_sq₀ (abs_nonneg _) hε.le).mpr (le_of_lt hi))
            _ = n * ε^2 := by simp [Finset.sum_const]
        have hsqrt : ‖y‖ ≤ ε * Real.sqrt n := by
          have h1 : ‖y‖^2 ≤ (ε * Real.sqrt n)^2 := by
            calc ‖y‖^2 ≤ n * ε^2 := hbound
              _ = ε^2 * n := by ring
              _ = (ε * Real.sqrt n)^2 := by
                  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          have heps_sqrt_nn : 0 ≤ ε * Real.sqrt n := by positivity
          have h2 := abs_le_of_sq_le_sq h1 heps_sqrt_nn
          rwa [abs_of_nonneg (norm_nonneg y)] at h2
        linarith
      obtain ⟨i, hi⟩ := hexists
      have hzero : stdMollifierEps ε (y i) = 0 := stdMollifierEps_eq_zero_of_abs_ge hε hi
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  have h_not_in_support : ∀ᶠ y in 𝓝 x, y ∉ Function.support (stdMollifierPi n ε) := by
    filter_upwards [h_zero_nhd] with y hy
    simp only [Function.mem_support, not_not, hy]
  rw [tsupport, mem_closure_iff_frequently] at hx
  exact hx.and_eventually h_not_in_support |>.exists.elim fun y hy =>
    hy.2 hy.1
end GaussianSobolev
