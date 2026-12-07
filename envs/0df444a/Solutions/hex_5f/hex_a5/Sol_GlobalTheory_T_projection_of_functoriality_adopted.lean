-- Prove2me | solution 1 for GlobalTheory.T.projection_of_functoriality_adopted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:07:12.456828+00:00
-- url     : https://prove2.me/submissions/146d2e2a-d2f2-4741-934f-8f6d0e8074b8

import Mathlib
import Definitions.hex_4c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionOfFunctorialityAdopted
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalRowTestKernel
import Definitions.hex_b3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionOfFunctorialityAdoptedStatement
import Theorems.hex_91.hex_5b.Thm_GlobalTheory_Adopt_projection_of_functoriality_adopted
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
open GlobalTheory.RowClaim
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → StepProj := by
  first | exact @GlobalTheory.Adopt.projection_of_functoriality_adopted | exact GlobalTheory.Adopt.projection_of_functoriality_adopted | (intros; apply GlobalTheory.Adopt.projection_of_functoriality_adopted <;> assumption)
end _root_.GlobalTheory.T
