-- Prove2me | solution 1 for GlobalTheory.T.rowSplitFiniteArchimedeanParts_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:40:30.804124+00:00
-- url     : https://prove2.me/submissions/ded8ffbc-3261-43c8-9879-80cd65e18604

import Mathlib
import Definitions.hex_72.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowSplitFiniteArchimedeanPartsOfSteps
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
import Definitions.hex_5d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowSplitFiniteArchimedeanPartsOfStepsStatement
import Theorems.hex_d8.hex_cb.Thm_GlobalTheory_NGRow_ngCut2P_of_steps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic GlobalTheory.NGRow
set_option maxHeartbeats 1000000
theorem solution : StepAnalyticConstantsP → StepSizes → StepClass → StepNormals → StepPoints → StepHeight → NGCut2P := by
  first | exact @GlobalTheory.NGRow.ngCut2P_of_steps | exact GlobalTheory.NGRow.ngCut2P_of_steps | (intros; apply GlobalTheory.NGRow.ngCut2P_of_steps <;> assumption)
