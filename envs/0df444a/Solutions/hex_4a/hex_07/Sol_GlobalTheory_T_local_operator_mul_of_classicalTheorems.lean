-- Prove2me | solution 1 for GlobalTheory.T.local_operator_mul_of_classicalTheorems
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:53:35.783381+00:00
-- url     : https://prove2.me/submissions/246b038c-5f7e-4bdc-95cd-caba66530d41

import Mathlib
import Definitions.hex_ab.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPublished
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_12.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPrintsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_1d.hex_8e.Thm_GlobalTheory_ThK_LemF_locOpMul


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
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.ThK.LemF.LocOpMul := by
  first | exact @GlobalTheory.ThK.LemF.locOpMul | exact GlobalTheory.ThK.LemF.locOpMul | (intros; apply GlobalTheory.ThK.LemF.locOpMul <;> assumption)
end _root_.GlobalTheory.T
