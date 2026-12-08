-- Prove2me | solution 1 for FiniteEnergyPlane.norm_diskJet2_sobolevNorm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:19:14.682117+00:00
-- url     : https://prove2.me/submissions/2f6fbd4b-0450-438f-acf0-f2a8d1976c5b

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- The norm of the `L⁴` 2-jet and the `W^{2,4}` norm of a map smooth on the closed unit disk are
comparable. -/
theorem solution (f : ℂ → V 1) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ENNReal.ofReal ‖diskJet2 f‖ ≤ DbarRegularity.sobolevNorm 2 4 (ball 0 1) f ∧
      DbarRegularity.sobolevNorm 2 4 (ball 0 1) f ≤ 3 * ENNReal.ofReal ‖diskJet2 f‖ := by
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
  have hm2 := hmemj 2 f hf
  have hB := hm1.eLpNorm_ne_top
  have hC := hm2.eLpNorm_ne_top
  have h0 : eLpNorm (iteratedFDeriv ℝ 0 f) 4 diskMeasure = eLpNorm f 4 diskMeasure :=
    eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun x => norm_iteratedFDeriv_zero)
  have hS : DbarRegularity.sobolevNorm 2 4 (ball 0 1) f =
      eLpNorm f 4 diskMeasure + eLpNorm (iteratedFDeriv ℝ 1 f) 4 diskMeasure
        + eLpNorm (iteratedFDeriv ℝ 2 f) 4 diskMeasure := by
    unfold DbarRegularity.sobolevNorm
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    exact congrArg (· + _ + _) h0
  have hN : ENNReal.ofReal ‖diskJet2 f‖ =
      max (eLpNorm f 4 diskMeasure) (max (eLpNorm (iteratedFDeriv ℝ 1 f) 4 diskMeasure)
        (eLpNorm (iteratedFDeriv ℝ 2 f) 4 diskMeasure)) := by
    unfold diskJet2 diskLpOrZero
    rw [dif_pos hm0, dif_pos hm1, dif_pos hm2, Prod.norm_def, Prod.norm_def]
    simp only [Lp.norm_toLp, ENNReal.ofReal_max, ENNReal.ofReal_toReal hA,
      ENNReal.ofReal_toReal hB, ENNReal.ofReal_toReal hC]
  rw [hS, hN]
  constructor
  · refine max_le ?_ (max_le ?_ ?_)
    · exact le_self_add.trans le_self_add
    · exact le_add_self.trans le_self_add
    · exact le_add_self
  · set M := max (eLpNorm f 4 diskMeasure) (max (eLpNorm (iteratedFDeriv ℝ 1 f) 4 diskMeasure)
        (eLpNorm (iteratedFDeriv ℝ 2 f) 4 diskMeasure))
    have h1 : eLpNorm f 4 diskMeasure ≤ M := le_max_left _ _
    have h2 : eLpNorm (iteratedFDeriv ℝ 1 f) 4 diskMeasure ≤ M :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h3 : eLpNorm (iteratedFDeriv ℝ 2 f) 4 diskMeasure ≤ M :=
      (le_max_right _ _).trans (le_max_right _ _)
    calc _ ≤ M + M + M := add_le_add (add_le_add h1 h2) h3
      _ = 3 * M := by ring


