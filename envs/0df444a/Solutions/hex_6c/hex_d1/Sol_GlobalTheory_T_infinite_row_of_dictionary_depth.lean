-- Prove2me | solution 1 for GlobalTheory.T.infinite_row_of_dictionary_depth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:05:35.363132+00:00
-- url     : https://prove2.me/submissions/4d6b879f-094f-4f08-843d-a9988fdc5519

import Mathlib
import Definitions.hex_7f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteRowOfDictionaryDepth
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_08.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteRowOfDictionaryDepthStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_3c.hex_94.Thm_GlobalTheory_SumSize_OppConj_infRowK_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → (∀ D, GlobalTheory.NormSum.Inp D) → DictK → DepthK → InfRowK := by
  first | exact @GlobalTheory.SumSize.OppConj.infRowK_main | exact GlobalTheory.SumSize.OppConj.infRowK_main | (intros; apply GlobalTheory.SumSize.OppConj.infRowK_main <;> assumption)
end _root_.GlobalTheory.T
