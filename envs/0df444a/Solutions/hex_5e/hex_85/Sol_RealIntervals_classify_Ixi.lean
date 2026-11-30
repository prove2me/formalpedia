-- Prove2me | solution 1 for RealIntervals.classify_Ixi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:37:39.743327+00:00
-- url     : https://prove2.me/submissions/df48a936-301c-49a5-b937-8f4412a6b629

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_cf.hex_b9.Thm_RealIntervals_Real_exists_isGLB
import Theorems.hex_7d.hex_e9.Thm_RealIntervals_characterize_Ioi
import Theorems.hex_19.hex_a1.Thm_RealIntervals_characterize_Ici

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} (conn : IsConnected X)
    (below : BddBelow X) (above : ¬ BddAbove X)
    : ∃ a : ℝ, (X = Ioi a ∨ X = Ici a) := by
  have ⟨infX, h_infX⟩ := Real.exists_isGLB (IsConnected.nonempty conn) below
  use infX
  by_cases infX_X : infX ∈ X
  . right; exact characterize_Ici conn h_infX infX_X above
  . left; exact characterize_Ioi conn h_infX infX_X above
end RealIntervals
