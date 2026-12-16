-- Prove2me | solution 1 for GlobalTheory.T.gaussManinPeriods_of_span_and_taylor_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:22:55.321646+00:00
-- url     : https://prove2.me/submissions/40f8c523-3912-44a9-8e1f-62a73f343aa7

import Mathlib
import Definitions.hex_05.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussManinPeriodsOfSpanAndTaylorClauses
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_f9.hex_81.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FamUnif
import Definitions.hex_02.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussManinPeriodsOfSpanAndTaylorClausesStatement
import Theorems.hex_d2.hex_e6.Thm_GlobalTheory_AnPer_gaussManinPeriods_of_span_taylor
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AnPer
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PSpan → PTaylor → GlobalTheory.Published.GaussManinPeriods := by
  first | exact @GlobalTheory.AnPer.gaussManinPeriods_of_span_taylor | exact GlobalTheory.AnPer.gaussManinPeriods_of_span_taylor | (intros; apply GlobalTheory.AnPer.gaussManinPeriods_of_span_taylor <;> assumption)
end _root_.GlobalTheory.T
