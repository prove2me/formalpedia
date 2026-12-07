-- Prove2me | solution 1 for GlobalTheory.T.finite_infinite_form_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:07.029536+00:00
-- url     : https://prove2.me/submissions/f6d6ee41-0ae6-4ec6-ae43-2b47a74b2b1a

import Mathlib
import Definitions.hex_88.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfiniteFormBounds
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfiniteFormBoundsStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_76.hex_0b.Thm_GlobalTheory_FormVal_form_fin_inf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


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
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → FinFormK ∧ InfFormK := by
  first | exact @GlobalTheory.FormVal.form_fin_inf | exact GlobalTheory.FormVal.form_fin_inf | (intros; apply GlobalTheory.FormVal.form_fin_inf <;> assumption)
end _root_.GlobalTheory.T
