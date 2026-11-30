-- Prove2me | solution 1 for GlobalTheory.T.torsorTrivialClosedPoints_of_origin_closedFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:52:33.545457+00:00
-- url     : https://prove2.me/submissions/f866433b-e919-4eec-bc74-19649c298bed

import Mathlib
import Definitions.hex_29.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialClosedPointsOfOriginClosedFibre
import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_11.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialClosedPointsOfOriginClosedFibreStatement
import Theorems.hex_07.hex_83.Thm_GlobalTheory_LocAcyc_Translate_keyClosedPts_of_keyOrigin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.LocAcyc.KeyOrigin → GlobalTheory.LocAcyc.KeyClosedPts := by
  first | (exact @GlobalTheory.LocAcyc.Translate.keyClosedPts_of_keyOrigin) | (exact GlobalTheory.LocAcyc.Translate.keyClosedPts_of_keyOrigin) | (intros; apply GlobalTheory.LocAcyc.Translate.keyClosedPts_of_keyOrigin  <;> assumption)
end _root_.GlobalTheory.T
