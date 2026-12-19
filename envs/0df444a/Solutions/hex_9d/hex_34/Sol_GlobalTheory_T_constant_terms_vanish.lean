-- Prove2me | solution 1 for GlobalTheory.T.constant_terms_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T23:40:11.136344+00:00
-- url     : https://prove2.me/submissions/72a835e5-d373-4fe0-a09f-09e9b2417863

import Mathlib
import Definitions.hex_dc.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermsVanish
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_6a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermsVanishStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_97.Thm_GlobalTheory_ThKCtZero_ctZero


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
theorem _root_.solution : GlobalTheory.ThK.KP → GlobalTheory.ThK.CTBigZero ∧ GlobalTheory.ThK.CTSmallZero := by
  first | exact @GlobalTheory.ThKCtZero.ctZero | exact GlobalTheory.ThKCtZero.ctZero | (intros; apply GlobalTheory.ThKCtZero.ctZero <;> assumption)
end _root_.GlobalTheory.T
