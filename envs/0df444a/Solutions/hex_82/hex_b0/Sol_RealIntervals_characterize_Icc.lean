-- Prove2me | solution 1 for RealIntervals.characterize_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:34:55.11642+00:00
-- url     : https://prove2.me/submissions/aa454651-3f60-4cac-8798-6bd25f2394e5

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_4a.hex_e0.Thm_RealIntervals_ordconn_of_connected
import Theorems.hex_b4.hex_be.Thm_RealIntervals_bdd_subset_Icc

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} (conn : IsConnected X) {infX supX : ℝ}
    (h_infX : IsGLB X infX) (h_supX : IsLUB X supX)
    (infX_X : infX ∈ X) (supX_X : supX ∈ X)
    : X = Icc infX supX := by
  apply Subset.antisymm
  . exact bdd_subset_Icc h_infX h_supX
  . exact (ordconn_of_connected conn) infX infX_X supX supX_X
end RealIntervals
