-- Prove2me | solution 2 for FiniteEnergyPlane.memLp_iteratedFDeriv_diskMeasure
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:34:02.324387+00:00
-- url     : https://prove2.me/submissions/7e654a86-b323-4dfa-b945-320d3240dfa4

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

open MeasureTheory Metric FiniteEnergyPlane Topology
open scoped ContDiff ENNReal

theorem solution {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : ℕ) (f : ℂ → X) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    MemLp (iteratedFDeriv ℝ j f) 4 diskMeasure := by
  have huniq : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
      ⟨0, interior_maximal ball_subset_closedBall isOpen_ball (by simp)⟩
  haveI : IsFiniteMeasure diskMeasure := ⟨by
    rw [diskMeasure, Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  -- The `j`-th derivative within the closed disk is continuous there, hence bounded.
  have hcontW : ContinuousOn (iteratedFDerivWithin ℝ j f (closedBall 0 1))
      (closedBall 0 1) :=
    hf.continuousOn_iteratedFDerivWithin (ENat.natCast_le_of_coe_top_le_withTop le_rfl j) huniq
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcontW
  -- On the open disk, the derivative within the closed disk agrees with the global one.
  have heq : ∀ x ∈ ball (0 : ℂ) 1,
      iteratedFDeriv ℝ j f x = iteratedFDerivWithin ℝ j f (closedBall 0 1) x := by
    intro x hx
    have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 x :=
      mem_nhds_iff.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, hx⟩
    have hAt : ContDiffAt ℝ j f x := (hf.contDiffAt hnhds).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
    exact (iteratedFDerivWithin_eq_iteratedFDeriv huniq hAt
      (ball_subset_closedBall hx)).symm
  have haesm : AEStronglyMeasurable (iteratedFDeriv ℝ j f) diskMeasure := by
    refine ((hcontW.aestronglyMeasurable_of_subset_isCompact (isCompact_closedBall (0 : ℂ) 1)
      measurableSet_ball ball_subset_closedBall).congr ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (heq x hx).symm
  refine MemLp.of_bound haesm C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [heq x hx]
  exact hC x (ball_subset_closedBall hx)
