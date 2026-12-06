-- Prove2me | solution 2 for GlobalTheory.T.generic_height_bound_of_local_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T23:25:52.666051+00:00
-- url     : https://prove2.me/submissions/6ff77509-05bc-41d6-b2a7-f8fef1f76a4b

import Mathlib
import Definitions.hex_68.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericHeightBoundOfLocalEstimates
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_StepLocGenPinnedGP
import Definitions.hex_91.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqWire
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericHeightBoundOfLocalEstimatesStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_24.hex_f1.Thm_GlobalTheory_SnPos_genCutP_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqSteps Formalism.L2.SG.Pf.MainEqAna GlobalTheory.SnPos
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : StepSizes → StepClassG → StepNormalsG → StepPointsG → StepHeightG → StepAnalyticGP → GenCutP := by
  first | exact @GlobalTheory.SnPos.genCutP_of_steps | exact GlobalTheory.SnPos.genCutP_of_steps | (intros; apply GlobalTheory.SnPos.genCutP_of_steps <;> assumption)
end _root_.GlobalTheory.T
