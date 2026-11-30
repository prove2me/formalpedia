-- Prove2me | solution 1 for RealIntervals.classify_connected_bounded_reals_nonempty_interior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:41:25.017822+00:00
-- url     : https://prove2.me/submissions/7c9d2359-ad9c-43a5-950e-bba1d5c23a61

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_96.hex_17.Thm_RealIntervals_classify_connected_bounded_reals

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution
    {X : Set ℝ} (conn : IsConnected X) (above : BddAbove X) (below : BddBelow X)
    (h : (interior X) ≠ ∅)
    : isBoundedInterval X := by
  rcases classify_connected_bounded_reals conn above below with ⟨a, ha⟩ | bdd
  . rw [ha, interior_singleton] at h
    exact (h rfl).elim
  . exact bdd
end RealIntervals
