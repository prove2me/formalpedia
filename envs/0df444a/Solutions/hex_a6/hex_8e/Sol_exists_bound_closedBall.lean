-- Prove2me | solution 1 for exists_bound_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:05:16.956125+00:00
-- url     : https://prove2.me/submissions/9c4ba435-c08c-481f-b978-a4bba4504226

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem solution {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    ∃ A, 0 ≤ A ∧ ∀ z ∈ closedBall (0 : ℂ) 1, |f z| ≤ A := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  exact ⟨max C 0, le_max_right _ _, fun z hz => (Real.norm_eq_abs _ ▸ hC z hz).trans (le_max_left _ _)⟩
