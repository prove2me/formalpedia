-- Prove2me | solution 2 for exists_bound_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:08:19.368145+00:00
-- url     : https://prove2.me/submissions/73537074-4c88-44db-a219-69594b1c60dc

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    ∃ A, 0 ≤ A ∧ ∀ z ∈ closedBall (0 : ℂ) 1, |f z| ≤ A := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  exact ⟨A, (norm_nonneg _).trans (hA 0 (mem_closedBall_self zero_le_one)),
    fun z hz => by simpa using hA z hz⟩
