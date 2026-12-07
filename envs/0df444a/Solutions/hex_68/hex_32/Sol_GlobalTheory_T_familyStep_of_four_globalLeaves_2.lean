-- Prove2me | solution 2 for GlobalTheory.T.familyStep_of_four_globalLeaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:53:43.860463+00:00
-- url     : https://prove2.me/submissions/f84a688e-b136-4b98-9818-5bb970ef22ef

import Mathlib
import Definitions.hex_1e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyStepOfFourGlobalLeaves
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyStepOfFourGlobalLeavesStatement
import Theorems.hex_eb.hex_14.Thm_GlobalTheory_stepFamC_of_globalLeaves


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
theorem _root_.solution : Formalism.L2.SG.FamDefs.OrbitFamilyIdentityNonGeneric → Formalism.L2.SG.FamDefs.WeightsNG → Formalism.L2.SG.FamDefs.ProductStructureNonGeneric → Formalism.L2.SG.FamDefs.ExistNG → Formalism.L2.SG.NGLocModel.StepFamC := by
  first | exact @GlobalTheory.stepFamC_of_globalLeaves | exact GlobalTheory.stepFamC_of_globalLeaves | (intros; apply GlobalTheory.stepFamC_of_globalLeaves <;> assumption)
end _root_.GlobalTheory.T
