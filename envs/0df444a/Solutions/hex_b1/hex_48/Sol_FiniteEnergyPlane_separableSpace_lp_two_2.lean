-- Prove2me | solution 2 for FiniteEnergyPlane.separableSpace_lp_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:02:02.324907+00:00
-- url     : https://prove2.me/submissions/bc43d831-bfb5-412a-a91d-7487d9f39f19

import Mathlib
theorem solution (I : Type) [Countable I] :
    TopologicalSpace.SeparableSpace (lp (fun _ : I => ℝ) 2) := by
  let b : HilbertBasis I ℝ (lp (fun _ : I => ℝ) 2) := default
  have hs : TopologicalSpace.IsSeparable (Set.range b) := (Set.countable_range _).isSeparable
  have h2 := hs.span (R := ℝ)
  have hd : Dense (Submodule.span ℝ (Set.range b) : Set (lp (fun _ : I => ℝ) 2)) := by
    have := b.dense_span
    simpa [Submodule.dense_iff_topologicalClosure_eq_top] using this
  have := h2.closure
  have h3 : TopologicalSpace.IsSeparable (Set.univ : Set (lp (fun _ : I => ℝ) 2)) := by
    rw [← hd.closure_eq]; exact h2.closure
  exact (TopologicalSpace.isSeparable_univ_iff).mp h3
