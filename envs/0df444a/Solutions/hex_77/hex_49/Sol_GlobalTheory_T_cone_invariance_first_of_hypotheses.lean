-- Prove2me | solution 1 for GlobalTheory.T.cone_invariance_first_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T15:05:51.756796+00:00
-- url     : https://prove2.me/submissions/b49106b9-d0a3-4d1d-a361-0db1eb7071e4

import Mathlib
import Definitions.hex_af.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeInvarianceFirstOfHyp
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeInvarianceFirstOfPrintsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_dd.hex_25.Thm_GlobalTheory_ThK_LemF_coneInvA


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
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.ThK.LemF.ConeInvA := by
  first | exact @GlobalTheory.ThK.LemF.coneInvA | exact GlobalTheory.ThK.LemF.coneInvA | (intros; apply GlobalTheory.ThK.LemF.coneInvA <;> assumption)
end _root_.GlobalTheory.T
