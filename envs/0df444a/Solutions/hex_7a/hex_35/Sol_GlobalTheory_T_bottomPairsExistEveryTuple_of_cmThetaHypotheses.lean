-- Prove2me | solution 1 for GlobalTheory.T.bottomPairsExistEveryTuple_of_cmThetaHypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:13:47.562796+00:00
-- url     : https://prove2.me/submissions/d36701a5-7788-40a6-82d6-5a68f30cc4e8

import Mathlib
import Definitions.hex_73.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomPairsExistEveryTupleOfCmThetaHypotheses
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomPairsExistEveryTupleOfCmThetaHypothesesStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SqTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ D, GlobalTheory.NormSum.Inp D) → BotExT := by
  first | exact @GlobalTheory.SqTop.botExT_holds | exact GlobalTheory.SqTop.botExT_holds | (intros; apply GlobalTheory.SqTop.botExT_holds <;> assumption)
end _root_.GlobalTheory.T
