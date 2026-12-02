-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.oneEndpoint_takeOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:33:44.888818+00:00
-- url     : https://prove2.me/submissions/43cab35b-97f3-4a80-9cf9-da1b534a8de8

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Theorems.hex_02.hex_f1.Thm_SquareMaximality_ClosedWalk_onePosition_takeOne

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n t : ℕ} (γ : OneWord n) (ht : t ≤ n) :
    oneEndpoint (takeOne γ ht) = onePosition γ t := by
  rw [oneEndpoint, onePosition_takeOne γ ht le_rfl]
end SquareMaximality.ClosedWalk
