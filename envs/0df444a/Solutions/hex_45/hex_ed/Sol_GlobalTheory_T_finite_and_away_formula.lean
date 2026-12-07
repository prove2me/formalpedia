-- Prove2me | solution 1 for GlobalTheory.T.finite_and_away_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:11:56.753484+00:00
-- url     : https://prove2.me/submissions/36ab0fdf-50d8-4b44-93a8-45f43ceb6e67

import Mathlib
import Definitions.hex_46.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAndAwayFormula
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_d9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAndAwayFormulaStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_32.hex_4b.Thm_GlobalTheory_Adopt_finite_and_away_formula
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SumSize
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SetAt → FinK → AwayK → FP @Comparison₂ := by
  first | exact @GlobalTheory.Adopt.finite_and_away_formula | exact GlobalTheory.Adopt.finite_and_away_formula | (intros; apply GlobalTheory.Adopt.finite_and_away_formula <;> assumption)
end _root_.GlobalTheory.T
