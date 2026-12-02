-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.oneEndpoint_dropLast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:26:37.168308+00:00
-- url     : https://prove2.me/submissions/47eaa9fc-ae3b-47cb-8927-0e679098e287

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
import Theorems.hex_82.hex_77.Thm_SquareMaximality_ClosedWalk_onePosition_dropLast

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (γ : OneWord (n + 1)) :
    oneEndpoint (dropLast γ) = onePosition γ n := by
  rw [oneEndpoint, onePosition_dropLast γ le_rfl]
end SquareMaximality.ClosedWalk
