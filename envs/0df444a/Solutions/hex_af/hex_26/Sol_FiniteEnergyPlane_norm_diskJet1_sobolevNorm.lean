-- Prove2me | solution 1 for FiniteEnergyPlane.norm_diskJet1_sobolevNorm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:19:03.818457+00:00
-- url     : https://prove2.me/submissions/86d29ff1-e8c7-4e85-a5b5-bf3e04030da2

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- The norm of the `L⁴` 1-jet and the `W^{1,4}` norm of a map smooth on the closed unit disk are
comparable. -/
theorem solution (f : ℂ → V 1) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ENNReal.ofReal ‖diskJet1 f‖ ≤ DbarRegularity.sobolevNorm 1 4 (ball 0 1) f ∧
      DbarRegularity.sobolevNorm 1 4 (ball 0 1) f ≤ 2 * ENNReal.ofReal ‖diskJet1 f‖ := by
  have hU : UniqueDiffOn ℝ (closedBall (0:ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall (0:ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  haveI : IsFiniteMeasure diskMeasure := ⟨by
    simp only [diskMeasure, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hnh : ∀ x ∈ ball (0:ℂ) 1, closedBall (0:ℂ) 1 ∈ nhds x := fun x hx =>
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  have hmemj : ∀ (j : ℕ) (h : ℂ → V 1), ContDiffOn ℝ ∞ h (closedBall 0 1) →
      MemLp (iteratedFDeriv ℝ j h) 4 diskMeasure := by
    intro j h hh
    have hm : ((j : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
    have hcont : ContinuousOn (iteratedFDerivWithin ℝ j h (closedBall 0 1)) (closedBall 0 1) :=
      hh.continuousOn_iteratedFDerivWithin hm hU
    have heq : ∀ x ∈ ball (0:ℂ) 1,
        iteratedFDerivWithin ℝ j h (closedBall 0 1) x = iteratedFDeriv ℝ j h x := fun x hx =>
      iteratedFDerivWithin_eq_iteratedFDeriv hU ((hh.contDiffAt (hnh x hx)).of_le hm)
        (ball_subset_closedBall hx)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hcont
    have hcont' : ContinuousOn (iteratedFDeriv ℝ j h) (ball 0 1) :=
      (hcont.mono ball_subset_closedBall).congr (fun x hx => (heq x hx).symm)
    refine MemLp.of_bound (hcont'.aestronglyMeasurable measurableSet_ball) C ?_
    refine ae_restrict_of_forall_mem measurableSet_ball (fun x hx => ?_)
    rw [← heq x hx]
    exact hC x (ball_subset_closedBall hx)
  have hmem0 : ∀ (h : ℂ → V 1), ContDiffOn ℝ ∞ h (closedBall 0 1) → MemLp h 4 diskMeasure := by
    intro h hh
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hh.continuousOn
    refine MemLp.of_bound ((hh.continuousOn.mono ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball) C ?_
    exact ae_restrict_of_forall_mem measurableSet_ball (fun x hx => hC x (ball_subset_closedBall hx))
  have hm0 := hmem0 f hf
  have hm1 := hmemj 1 f hf
  have hA := hm0.eLpNorm_ne_top
  have hB := hm1.eLpNorm_ne_top
  have h0 : eLpNorm (iteratedFDeriv ℝ 0 f) 4 diskMeasure = eLpNorm f 4 diskMeasure :=
    eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun x => norm_iteratedFDeriv_zero)
  have hS : DbarRegularity.sobolevNorm 1 4 (ball 0 1) f =
      eLpNorm f 4 diskMeasure + eLpNorm (iteratedFDeriv ℝ 1 f) 4 diskMeasure := by
    unfold DbarRegularity.sobolevNorm
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    exact congrArg (· + _) h0
  have hN : ENNReal.ofReal ‖diskJet1 f‖ =
      max (eLpNorm f 4 diskMeasure) (eLpNorm (iteratedFDeriv ℝ 1 f) 4 diskMeasure) := by
    unfold diskJet1 diskLpOrZero
    rw [dif_pos hm0, dif_pos hm1, Prod.norm_def]
    simp only [Lp.norm_toLp, ENNReal.ofReal_max, ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal hB]
  rw [hS, hN]
  constructor
  · exact max_le le_self_add le_add_self
  · exact (add_le_add (le_max_left _ _) (le_max_right _ _)).trans (two_mul _).symm.le


