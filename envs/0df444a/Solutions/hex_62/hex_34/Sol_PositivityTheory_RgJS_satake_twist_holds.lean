-- Prove2me | solution 1 for PositivityTheory.RgJS.satake_twist_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:25:27.644098+00:00
-- url     : https://prove2.me/submissions/2cec64e5-ed10-47b6-b2b3-8ae947f37f52

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_f4.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_SatakeTwists_SatakeTwistHolds
import Theorems.hex_1b.hex_53.Thm_GlobalTheory_SphGal_hasSatGL_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgJS
open GlobalTheory.CuspRep
namespace PositivityTheory.RgJS
theorem _root_.solution : SatTw := by
  intro E _ _ _ m π χ w B hχ h
  induction π using Quotient.inductionOn
  exact GlobalTheory.SphGal.hasSatGL_twist _ _ _ χ w B hχ h
end PositivityTheory.RgJS
