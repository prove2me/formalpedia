-- Prove2me | solution 1 for GaussianSobolev.stdMollifierPi_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:33:28.380446+00:00
-- url     : https://prove2.me/submissions/51c23d5e-28d7-4430-9bc3-d112b39b0253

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
    HasCompactSupport (stdMollifierPi n ε) := by
  -- The support is contained in the cube {x : ∀ i, |x i| < ε}
  -- which is contained in closedBall 0 (ε * √n)
  apply HasCompactSupport.intro' (K := Metric.closedBall (0 : E n) (ε * Real.sqrt n))
  · exact isCompact_closedBall 0 _
  · exact Metric.isClosed_closedBall
  · intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right] at hx
    push Not at hx
    unfold stdMollifierPi
    -- If ‖x‖ > ε√n, by pigeonhole some |x i| ≥ ε
    -- Proof: if all |x i| < ε, then ‖x‖² = ∑ᵢ (x i)² < n * ε² = (ε√n)², contradiction
    by_cases hn : n = 0
    · -- For n = 0, E 0 is trivial and ‖x‖ = 0, contradicting hx : 0 < ‖x‖
      subst hn
      have hnorm_zero : ‖x‖ = 0 := by
        simp only [EuclideanSpace.norm_eq, Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero]
      simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, hnorm_zero] at hx
      exact absurd hx (lt_irrefl 0)
    · have hexists : ∃ i : Fin n, ε ≤ |x i| := by
        by_contra h
        push Not at h
        have hbound : ‖x‖^2 ≤ n * ε^2 := by
          have hnorm_sq : ‖x‖^2 = ∑ i : Fin n, ‖x i‖^2 := EuclideanSpace.norm_sq_eq x
          rw [hnorm_sq]
          calc ∑ i : Fin n, ‖x i‖^2
              ≤ ∑ i : Fin n, ε^2 := Finset.sum_le_sum (fun i _ => by
                  have hi := h i
                  simp only [Real.norm_eq_abs]
                  -- Since |x i| ≥ 0 and ε ≥ 0, use sq_le_sq₀
                  exact (sq_le_sq₀ (abs_nonneg _) hε.le).mpr (le_of_lt hi))
            _ = n * ε^2 := by simp [Finset.sum_const]
        have hsqrt : ‖x‖ ≤ ε * Real.sqrt n := by
          have h1 : ‖x‖^2 ≤ (ε * Real.sqrt n)^2 := by
            calc ‖x‖^2 ≤ n * ε^2 := hbound
              _ = ε^2 * n := by ring
              _ = (ε * Real.sqrt n)^2 := by
                  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          have heps_sqrt_nn : 0 ≤ ε * Real.sqrt n := by positivity
          have h2 := abs_le_of_sq_le_sq h1 heps_sqrt_nn
          rwa [abs_of_nonneg (norm_nonneg x)] at h2
        linarith
      obtain ⟨i, hi⟩ := hexists
      have hzero : stdMollifierEps ε (x i) = 0 := stdMollifierEps_eq_zero_of_abs_ge hε hi
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
end GaussianSobolev
