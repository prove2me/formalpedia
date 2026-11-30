-- Prove2me | solution 1 for RealIntervals.characterize_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:36:11.349255+00:00
-- url     : https://prove2.me/submissions/c6e88808-b8ca-41c9-b759-60c2aa50f8c5

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_c4.hex_cc.Thm_RealIntervals_connected_bddBelow_subset_contains_Ioo
import Theorems.hex_00.hex_6e.Thm_RealIntervals_excluded_infX_lt_x

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} (conn : IsConnected X)
    {infX : ℝ} (h_infX : IsGLB X infX) (infX_X : infX ∉ X)
    (above : ¬ BddAbove X) : X = Ioi infX := by
  rw [bddAbove_def] at above; push Not at above
  apply Subset.antisymm
  . intro x xX
    exact excluded_infX_lt_x xX h_infX infX_X
  . intro x infX_lt_x
    rw [mem_Ioi] at infX_lt_x
    let ⟨B, BX, Bbig⟩ := above x
    have : Ioo infX B ⊆ X :=
      connected_bddBelow_subset_contains_Ioo conn h_infX BX
    exact this ⟨infX_lt_x, Bbig⟩
end RealIntervals
