-- Prove2me | solution 1 for GlobalTheory.T.familyLocalObjectsExistAtTerms_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:11:29.994911+00:00
-- url     : https://prove2.me/submissions/430aa658-604b-4df1-b8c3-ab6db04f28f7

import Mathlib
import Definitions.hex_68.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyLocalObjectsExistAtTermsProof
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyLocalObjectsExistAtTermsProofStatement
import Theorems.hex_da.hex_3c.Thm_GlobalTheory_SnFam_existFam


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
theorem _root_.solution : GlobalTheory.SnFam.ExistFam := by
  first | exact @GlobalTheory.SnFam.existFam | exact GlobalTheory.SnFam.existFam | (intros; apply GlobalTheory.SnFam.existFam <;> assumption)
end _root_.GlobalTheory.T
