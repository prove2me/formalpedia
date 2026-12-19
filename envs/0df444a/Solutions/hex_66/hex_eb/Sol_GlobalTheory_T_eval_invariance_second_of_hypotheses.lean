-- Prove2me | solution 1 for GlobalTheory.T.eval_invariance_second_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T14:06:23.059433+00:00
-- url     : https://prove2.me/submissions/8df2ffb9-e6ba-46c3-a4b7-ac0adc4a3ea5

import Mathlib
import Definitions.hex_aa.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceSecondOfHyp
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_37.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceSecondOfPrintsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_6c.hex_78.Thm_GlobalTheory_ThK_LemF_evInvB_of_hypotheses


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
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.ThK.LemF.EvInvB := by
  first | exact @GlobalTheory.ThK.LemF.evInvB_of_hypotheses | exact GlobalTheory.ThK.LemF.evInvB_of_hypotheses | (intros; apply GlobalTheory.ThK.LemF.evInvB_of_hypotheses <;> assumption)
end _root_.GlobalTheory.T
