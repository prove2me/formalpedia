-- Prove2me | solution 1 for RealIntervals.other_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:42:29.097703+00:00
-- url     : https://prove2.me/submissions/fc952006-958b-41b0-a676-4d1fb639be06

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_91.hex_41.Thm_RealIntervals_classify_connected_bounded_reals_nonempty_interior
import Theorems.hex_d0.hex_c0.Thm_RealIntervals_frontier_BoundedInterval
import Theorems.hex_af.hex_f5.Thm_RealIntervals_pair_has_other
attribute [local simp] RealIntervals.frontier_BoundedInterval

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution
    {X : Set ℝ} (int : (interior X) ≠ ∅)
    (conn : IsConnected X) (above : BddAbove X) (below : BddBelow X)
    (a : ℝ) (ha: a ∈ frontier X) : ∃b : ℝ, b ∈ frontier X ∧ b ≠ a:= by
  have ⟨I, XI⟩ := classify_connected_bounded_reals_nonempty_interior conn above below int
  rw [XI, frontier_BoundedInterval]
  rw [XI, frontier_BoundedInterval] at ha
  have : I.left_endpoint ≠ I.right_endpoint := by
    exact ne_of_lt I.left_lt_right
  exact pair_has_other (ne_of_lt I.left_lt_right) ha
end RealIntervals
