-- Prove2me | solution 1 for Moise.totally_disconnected_compact_plane_tame
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T14:19:35.914481+00:00
-- url     : https://prove2.me/submissions/3f3430a9-3a8a-455d-8d4f-ac77ca5cce42
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_f9.hex_34.Thm_compact_totally_disconnected_plane_subset_arc
import Theorems.hex_9a.hex_e0.Thm_arc_in_plane_tame
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected
set_option autoImplicit false

theorem solution
    (X : Set (EuclideanSpace ℝ (Fin 2)))
    (hcomp : IsCompact X) (hdisc : IsTotallyDisconnected X) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ x ∈ X, (h x) 1 = 0 := by
  obtain ⟨f, hf, hXf⟩ := compact_totally_disconnected_plane_subset_arc X hcomp hdisc
  obtain ⟨h, hh⟩ := arc_in_plane_tame f hf
  refine ⟨h, fun x hx => ?_⟩
  obtain ⟨t, rfl⟩ := hXf hx
  exact hh t

