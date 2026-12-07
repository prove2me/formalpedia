-- Prove2me | solution 1 for GlobalTheory.Adopt.projection_of_functoriality_adopted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:06:56.210474+00:00
-- url     : https://prove2.me/submissions/6109adb8-fa4f-4584-ac62-97c7d17f9e60

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalRowTestKernel
import Definitions.hex_17.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftSchurMultiplierCompatibility
import Definitions.hex_79.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActEqTranslate
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_4c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionOfFunctorialityAdopted
import Theorems.hex_34.hex_d2.Thm_ThetaProjectionIdempotent_CompanionTheory_Member_projection_of_functoriality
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
namespace _root_.GlobalTheory.Adopt
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → StepProj := by
  first | exact @ThetaProjectionIdempotent.CompanionTheory.Member.projection_of_functoriality | exact ThetaProjectionIdempotent.CompanionTheory.Member.projection_of_functoriality | (intros; apply ThetaProjectionIdempotent.CompanionTheory.Member.projection_of_functoriality <;> assumption)
end _root_.GlobalTheory.Adopt
