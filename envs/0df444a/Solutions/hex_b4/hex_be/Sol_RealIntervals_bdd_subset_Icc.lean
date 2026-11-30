-- Prove2me | solution 1 for RealIntervals.bdd_subset_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:32:54.882678+00:00
-- url     : https://prove2.me/submissions/de97e204-afcb-4f31-a1b2-f6be0a64233b

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
theorem _root_.solution
    {X : Set ℝ} {infX supX : ℝ}
    (h_infX : IsGLB X infX) (h_supX : IsLUB X supX)
    : X ⊆ Icc infX supX := by
  intro x xX
  exact ⟨h_infX.1 xX, h_supX.1 xX⟩
end RealIntervals
