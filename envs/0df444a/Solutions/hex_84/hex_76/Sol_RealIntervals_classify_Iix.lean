-- Prove2me | solution 1 for RealIntervals.classify_Iix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:37:55.26346+00:00
-- url     : https://prove2.me/submissions/8630daeb-00aa-43c7-9ae6-5d65f8a41f76

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_92.hex_8c.Thm_RealIntervals_characterize_Iio
import Theorems.hex_3d.hex_be.Thm_RealIntervals_characterize_Iic

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} (conn : IsConnected X)
    (below : ¬ BddBelow X) (above : BddAbove X)
    : ∃ a : ℝ, (X = Iio a ∨ X = Iic a) := by
  have ⟨supX, h_supX⟩ := Real.exists_isLUB (IsConnected.nonempty conn) above
  use supX
  by_cases supX_X : supX ∈ X
  . right; exact characterize_Iic conn h_supX supX_X below
  . left; exact characterize_Iio conn h_supX supX_X below
end RealIntervals
