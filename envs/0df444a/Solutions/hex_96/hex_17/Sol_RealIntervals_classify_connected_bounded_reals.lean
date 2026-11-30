-- Prove2me | solution 1 for RealIntervals.classify_connected_bounded_reals
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:39:53.198331+00:00
-- url     : https://prove2.me/submissions/a856b832-f323-4506-a9bb-607b43f95838

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_cf.hex_b9.Thm_RealIntervals_Real_exists_isGLB
import Theorems.hex_0b.hex_c3.Thm_RealIntervals_characterize_singleton
import Theorems.hex_cf.hex_5a.Thm_RealIntervals_classify_connected_reals_with_GLB_lt_LUB

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution
    {X : Set ℝ} (conn : IsConnected X) (above : BddAbove X) (below : BddBelow X)
    : isSingleton X ∨ isBoundedInterval X := by
  have nonempty := IsConnected.nonempty conn
  have ⟨supX, h_supX⟩ := Real.exists_isLUB nonempty above
  have ⟨infX, h_infX⟩ := Real.exists_isGLB nonempty below
  by_cases inf_eq_sup : infX = supX
  . left; rw [isSingleton]; use infX
    rw [← inf_eq_sup] at h_supX
    apply characterize_singleton h_infX h_supX
  . right
    have : infX ≤ supX := isGLB_le_isLUB h_infX h_supX nonempty
    have : infX < supX := Ne.lt_of_le inf_eq_sup this
    exact classify_connected_reals_with_GLB_lt_LUB conn h_infX h_supX this
end RealIntervals
