-- Prove2me | solution 1 for LZCBorelCaratheodory.real_part_le_boundaryRealSup_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:46:05.876252+00:00
-- url     : https://prove2.me/submissions/972f94ef-25d8-46c9-895e-c49d7ed7f984

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Theorems.hex_61.hex_6e.Thm_LZCBorelCaratheodory_real_part_le_boundaryRealSup

set_option autoImplicit false
open Complex Real Filter Topology
open scoped BigOperators ComplexConjugate
open LZCBorelCaratheodory
noncomputable section
namespace LZCBorelCaratheodory
theorem _root_.solution (g : ℂ → ℂ) (R : ℝ)
    (_h_R : 0 < R)
    (h_holo : ∀ w : ℂ, ‖w‖ ≤ R → DifferentiableAt ℂ g w)
    (h_bdd : BddAbove {x | ∃ ζ : ℂ, ‖ζ‖ = R ∧ x = (g ζ).re})
    {w : ℂ} (hw : ‖w‖ ≤ R) :
    (g w).re ≤ boundaryRealSup g R := by
  set A := boundaryRealSup g R with hA_def
  -- Strategy: Apply maximum modulus principle to exp(g)
  -- Since ‖exp(g(z))‖ = exp(Re(g(z))), bounding ‖exp(g)‖ bounds Re(g)
  set f := Complex.exp ∘ g with hf_def
  have hf_diff : ∀ z : ℂ, ‖z‖ < R → DifferentiableAt ℂ f z := by
    intro z hz
    apply DifferentiableAt.comp
    · exact Complex.differentiableAt_exp
    · exact h_holo z (le_of_lt hz)
  have norm_exp_eq : ∀ z, ‖f z‖ = Real.exp (g z).re := by
    intro z
    simp [f, Complex.norm_exp]
  have h_boundary : ∀ ζ : ℂ, ‖ζ‖ = R → ‖f ζ‖ ≤ Real.exp A := by
    intro ζ hζ
    rw [norm_exp_eq]
    apply Real.exp_le_exp.mpr
    exact real_part_le_boundaryRealSup g R h_bdd hζ
  have hf_le : ‖f w‖ ≤ Real.exp A := by
    by_cases hw_strict : ‖w‖ < R
    · -- Case: ‖w‖ < R (interior point)
      set U := Metric.ball (0 : ℂ) R with hU_def
      have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball
      have hf_diffcont : DiffContOnCl ℂ f U := by
        constructor
        · intro z hz
          have hz_norm : ‖z‖ < R := by
            simpa only [U, Metric.mem_ball, dist_eq_norm, sub_zero] using hz
          exact (hf_diff z hz_norm).differentiableWithinAt
        · intro z hz
          have hz_norm : ‖z‖ ≤ R := by
            apply Metric.closure_ball_subset_closedBall at hz
            simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hz
          have : DifferentiableAt ℂ f z := by
            apply DifferentiableAt.comp
            · exact Complex.differentiableAt_exp
            · exact h_holo z hz_norm
          exact this.continuousAt.continuousWithinAt
      have hw_closure : w ∈ closure U := by
        apply subset_closure
        simpa only [U, Metric.mem_ball, dist_eq_norm, sub_zero] using hw_strict
      apply Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hf_diffcont _ hw_closure
      intro z hz
      have hz_sphere : ‖z‖ = R := by
        have : z ∈ frontier U → ‖z‖ ≤ R := by
          intro h
          have := frontier_subset_closure h
          have := Metric.closure_ball_subset_closedBall this
          simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using this
        have hz_le : ‖z‖ ≤ R := this hz
        have hz_ge : R ≤ ‖z‖ := by
          by_contra h
          push Not at h
          have : z ∈ U := by
            simpa only [U, Metric.mem_ball, dist_eq_norm, sub_zero] using h
          have hz_interior : z ∈ interior U := by
            rw [Metric.isOpen_ball.interior_eq]
            exact this
          have h_disj : Disjoint (interior U) (frontier U) := disjoint_interior_frontier
          have : z ∉ frontier U := Set.disjoint_left.mp h_disj hz_interior
          contradiction
        exact le_antisymm hz_le hz_ge
      exact h_boundary z hz_sphere
    · -- Case: ‖w‖ = R (boundary point)
      push Not at hw_strict
      have hw_eq : ‖w‖ = R := le_antisymm hw hw_strict
      exact h_boundary w hw_eq
  rw [norm_exp_eq] at hf_le
  exact Real.exp_le_exp.mp hf_le
end LZCBorelCaratheodory
