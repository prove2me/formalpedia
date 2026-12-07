-- Prove2me | solution 2 for FirstPassageLinearTransport.targetScale_rat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:03.884496+00:00
-- url     : https://prove2.me/submissions/b3976194-d9c2-4a32-b889-05364fc62eb1

import Definitions.hex_d9.hex_42.Def_FirstPassageLinearTransport_FirstBadEnvelope
import Definitions.hex_37.hex_d3.Def_FirstPassageLinearTransport_Pullback
import Definitions.hex_81.hex_72.Def_FirstPassageLinearTransport_RecertificationStep
set_option autoImplicit true
open FirstPassageLinearTransport
noncomputable section
theorem solution (r : ℚ) (m : ℕ) :
    targetScale (r : ℝ) m = 2 ^ rationalTargetRank r m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
