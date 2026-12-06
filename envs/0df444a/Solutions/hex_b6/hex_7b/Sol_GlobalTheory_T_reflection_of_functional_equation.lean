-- Prove2me | solution 1 for GlobalTheory.T.reflection_of_functional_equation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:09:25.835941+00:00
-- url     : https://prove2.me/submissions/c6987962-b0cd-4ec4-8123-cb4fc366265c

import Mathlib
import Definitions.hex_d3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReflectionOfFunctionalEquation
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReflectionOfFunctionalEquationStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_6f.hex_81.Thm_GlobalTheory_SqTop_refl_of_functionalEquation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.HeckeTateFunctionalEquation → GlobalTheory.SqTop.FieldDat → GlobalTheory.SqTop.LNe → GlobalTheory.SqTop.Refl := by
  first | exact @GlobalTheory.SqTop.refl_of_functionalEquation | exact GlobalTheory.SqTop.refl_of_functionalEquation | (intros; apply GlobalTheory.SqTop.refl_of_functionalEquation <;> assumption)
end _root_.GlobalTheory.T
