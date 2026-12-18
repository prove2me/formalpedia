-- Prove2me | solution 1 for GlobalTheory.T.eval_zero_local_law_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:31:07.605704+00:00
-- url     : https://prove2.me/submissions/e7ca4008-61a4-40fe-b261-465040e98651

import Mathlib
import Definitions.hex_ca.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZeroLocalLawOfHyp
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_92.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZeroLocalLawOfPrintsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_99.hex_2a.Thm_GlobalTheory_ThK_LemF_evZeroLocLaw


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
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.ThK.LemF.EvZeroLocLaw := by
  first | exact @GlobalTheory.ThK.LemF.evZeroLocLaw | exact GlobalTheory.ThK.LemF.evZeroLocLaw | (intros; apply GlobalTheory.ThK.LemF.evZeroLocLaw <;> assumption)
end _root_.GlobalTheory.T
