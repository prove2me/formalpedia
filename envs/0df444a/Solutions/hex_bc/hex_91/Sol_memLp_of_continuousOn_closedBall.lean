-- Prove2me | solution 1 for memLp_of_continuousOn_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:12:27.9032+00:00
-- url     : https://prove2.me/submissions/08987092-8b49-47ef-8453-f67714b8ee33

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_a6.hex_8e.Thm_exists_bound_closedBall


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {φ : ℂ → ℝ} (hφ : ContinuousOn φ (closedBall 0 1)) :
    MemLp φ 2 (volume.restrict (ball (0 : ℂ) 1)) := by
  obtain ⟨C, -, hC⟩ := exists_bound_closedBall hφ
  refine MemLp.of_bound ((hφ.mono ball_subset_closedBall).aestronglyMeasurable
    measurableSet_ball) C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rw [Real.norm_eq_abs]; exact hC z (ball_subset_closedBall hz)
