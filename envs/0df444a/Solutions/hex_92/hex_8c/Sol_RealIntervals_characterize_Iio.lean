-- Prove2me | solution 1 for RealIntervals.characterize_Iio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:36:25.659546+00:00
-- url     : https://prove2.me/submissions/fceb0cd2-fc44-4800-ae04-61d0d6f0e75d

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_7b.hex_d3.Thm_RealIntervals_connected_bddAbove_subset_contains_Ioo
import Theorems.hex_9d.hex_3f.Thm_RealIntervals_x_lt_excluded_supX

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} (conn : IsConnected X)
    {supX : ℝ} (h_supX : IsLUB X supX) (supX_X : supX ∉ X)
    (below : ¬ BddBelow X) : X = Iio supX := by
  rw [bddBelow_def] at below; push Not at below
  apply Set.Subset.antisymm
  . intro x xX
    exact x_lt_excluded_supX xX h_supX supX_X
  . intro x x_lt_supX
    rw [Set.mem_Iio] at x_lt_supX
    let ⟨A, AX, Asmall⟩ := below x
    have : Set.Ioo A supX ⊆ X :=
      connected_bddAbove_subset_contains_Ioo conn h_supX AX
    exact this ⟨Asmall, x_lt_supX⟩
end RealIntervals
