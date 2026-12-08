-- Prove2me | solution 1 for FiniteEnergyPlane.memLp_iteratedFDeriv_diskMeasure
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:15:13.270066+00:00
-- url     : https://prove2.me/submissions/ae627853-7179-4420-aa53-1db1a9efc5d0

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- Every iterated derivative of a map smooth on the closed unit disk is in `L⁴` of the open
unit disk. -/
theorem solution {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : ℕ) (f : ℂ → X) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    MemLp (iteratedFDeriv ℝ j f) 4 diskMeasure := by
  have hm : ((j : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by first | exact_mod_cast le_top | simp | exact WithTop.coe_le_coe.mpr le_top
  have hU : UniqueDiffOn ℝ (closedBall (0:ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall (0:ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  have hcont : ContinuousOn (iteratedFDerivWithin ℝ j f (closedBall 0 1)) (closedBall 0 1) :=
    hf.continuousOn_iteratedFDerivWithin hm hU
  have heq : ∀ x ∈ ball (0:ℂ) 1,
      iteratedFDerivWithin ℝ j f (closedBall 0 1) x = iteratedFDeriv ℝ j f x := by
    intro x hx
    have hnhds : closedBall (0:ℂ) 1 ∈ nhds x :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
    exact iteratedFDerivWithin_eq_iteratedFDeriv hU ((hf.contDiffAt hnhds).of_le hm)
      (ball_subset_closedBall hx)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hcont
  have hcont' : ContinuousOn (iteratedFDeriv ℝ j f) (ball 0 1) :=
    (hcont.mono ball_subset_closedBall).congr (fun x hx => (heq x hx).symm)
  haveI : IsFiniteMeasure diskMeasure := ⟨by
    simp only [diskMeasure, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine MemLp.of_bound (hcont'.aestronglyMeasurable measurableSet_ball) C ?_
  refine ae_restrict_of_forall_mem measurableSet_ball (fun x hx => ?_)
  rw [← heq x hx]
  exact hC x (ball_subset_closedBall hx)


