-- Prove2me | solution 1 for GlobalTheory.T.twisted_conj_coef_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:41:20.964154+00:00
-- url     : https://prove2.me/submissions/f88afe1b-9934-4e0f-827c-967518454b3b

import Mathlib
import Definitions.hex_33.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjCoefAt
import Definitions.hex_a0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfRoot
import Definitions.hex_96.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjCoefAtStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_45.hex_c5.Thm_GlobalTheory_BigOn_Exp_TwConj_coefAt_of_twAdm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : TwAdm → GlobalTheory.BigOn.Exp.TwConj.CoefAt := by
  first | exact @GlobalTheory.BigOn.Exp.TwConj.coefAt_of_twAdm | exact GlobalTheory.BigOn.Exp.TwConj.coefAt_of_twAdm | (intros; apply GlobalTheory.BigOn.Exp.TwConj.coefAt_of_twAdm <;> assumption)
end _root_.GlobalTheory.T
