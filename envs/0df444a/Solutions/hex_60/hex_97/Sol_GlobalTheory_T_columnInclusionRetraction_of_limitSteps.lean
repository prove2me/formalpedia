-- Prove2me | solution 1 for GlobalTheory.T.columnInclusionRetraction_of_limitSteps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:46:47.454129+00:00
-- url     : https://prove2.me/submissions/009343fa-0008-4c8c-a910-4153091feaa0

import Mathlib
import Definitions.hex_a4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRetractionOfLimitSteps
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRetractionOfLimitStepsStatement
import Theorems.hex_a0.hex_f9.Thm_GlobalTheory_IsoTriv_retrSt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IsoTriv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LimActSt → LimPtSt → InvSt → RetrSt := by
  first | exact @GlobalTheory.IsoTriv.retrSt_of | exact GlobalTheory.IsoTriv.retrSt_of | (intros; apply GlobalTheory.IsoTriv.retrSt_of <;> assumption)
end _root_.GlobalTheory.T
