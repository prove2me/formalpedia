-- Prove2me | solution 1 for GaussianSobolev.smoothCutoffR_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:19:34.409519+00:00
-- url     : https://prove2.me/submissions/bc0d0f16-2293-4fda-afd5-b794f8c178fc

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
import Theorems.hex_c4.hex_88.Thm_GaussianSobolev_smoothCutoff_contDiff
import Theorems.hex_c1.hex_17.Thm_GaussianSobolev_smoothCutoffR_eq_one_of_norm_le

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {R : ℝ} (hR : 0 < R) : ContDiff ℝ (⊤ : ℕ∞) (smoothCutoffR R : E n → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < R
  · -- Case: ‖x‖ < R, so smoothCutoffR R is locally constant = 1
    have h_eq : ∀ᶠ y in nhds x, smoothCutoffR R y = 1 := by
      have hmem : Metric.ball x (R - ‖x‖) ∈ nhds x := Metric.ball_mem_nhds x (by linarith)
      filter_upwards [hmem] with y hy
      apply smoothCutoffR_eq_one_of_norm_le hR
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have h2 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
        calc ‖y‖ = ‖x + (y - x)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le x (y - x)
      linarith
    have h_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : E n => (1 : ℝ)) x := contDiffAt_const
    apply h_const.congr_of_eventuallyEq
    filter_upwards [h_eq] with y hy
    simp [hy]
  · -- Case: ‖x‖ ≥ R, so x ≠ 0 and norm is smooth at x (EuclideanSpace has InnerProductSpace)
    push Not at hx
    have hx_ne : x ≠ 0 := by
      intro h
      rw [h, norm_zero] at hx
      linarith
    unfold smoothCutoffR
    -- Compose: smoothCutoff ∘ (· / R) ∘ norm
    -- norm is smooth at x ≠ 0 for InnerProductSpace
    have h_norm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E n => ‖y‖) x := contDiffAt_norm ℝ hx_ne
    have h_div : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t / R) := contDiff_id.div_const R
    have h_comp1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E n => ‖y‖ / R) x :=
      h_div.contDiffAt.comp x h_norm
    exact smoothCutoff_contDiff.contDiffAt.comp x h_comp1
end GaussianSobolev
