-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.signValue_not
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:20:46.484152+00:00
-- url     : https://prove2.me/submissions/66c12d35-af74-44c5-b064-2fed75a14c05

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (b : Bool) : signValue (!b) = -signValue b := by
  cases b <;> rfl
end SquareMaximality.ClosedWalk
