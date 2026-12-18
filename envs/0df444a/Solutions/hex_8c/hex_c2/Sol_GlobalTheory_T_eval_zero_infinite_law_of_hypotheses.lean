-- Prove2me | solution 1 for GlobalTheory.T.eval_zero_infinite_law_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T03:29:59.784276+00:00
-- url     : https://prove2.me/submissions/d1160956-d8d2-48c4-a909-5b02699d5377

import Mathlib
import Definitions.hex_32.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZeroInfiniteLawOfHyp
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_b5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZeroInfiniteLawOfPrintsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_14.hex_c1.Thm_GlobalTheory_ThK_LemF_evZeroInfLaw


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
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.ThK.LemF.EvZeroInfLaw := by
  first | exact @GlobalTheory.ThK.LemF.evZeroInfLaw | exact GlobalTheory.ThK.LemF.evZeroInfLaw | (intros; apply GlobalTheory.ThK.LemF.evZeroInfLaw <;> assumption)
end _root_.GlobalTheory.T
