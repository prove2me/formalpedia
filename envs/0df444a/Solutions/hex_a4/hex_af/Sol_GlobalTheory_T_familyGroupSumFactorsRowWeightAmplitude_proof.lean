-- Prove2me | solution 1 for GlobalTheory.T.familyGroupSumFactorsRowWeightAmplitude_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:15:52.318706+00:00
-- url     : https://prove2.me/submissions/fa67f87b-f53a-4903-976d-e118dba4343f

import Mathlib
import Definitions.hex_3d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyGroupSumFactorsRowWeightAmplitudeProof
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_2d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyGroupSumFactorsRowWeightAmplitudeProofStatement
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_FamilyNormRational_familyGroupSumFactorsRowWeightAmplitude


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
theorem _root_.solution : GlobalTheory.SnFam.FamilyGroupSumFactorsWeightAmplitude := by
  first | exact @GlobalTheory.FamilyNormRational.familyGroupSumFactorsRowWeightAmplitude | exact GlobalTheory.FamilyNormRational.familyGroupSumFactorsRowWeightAmplitude | (intros; apply GlobalTheory.FamilyNormRational.familyGroupSumFactorsRowWeightAmplitude <;> assumption)
end _root_.GlobalTheory.T
