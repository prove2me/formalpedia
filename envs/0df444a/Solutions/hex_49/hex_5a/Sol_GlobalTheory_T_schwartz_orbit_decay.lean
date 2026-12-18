-- Prove2me | solution 1 for GlobalTheory.T.schwartz_orbit_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:16:04.575103+00:00
-- url     : https://prove2.me/submissions/584728bb-5bde-48df-bb44-3962fbf5f403

import Mathlib
import Definitions.hex_83.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecay
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecayStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_20.hex_31.Thm_GlobalTheory_ThKSoDecay_soDecay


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
theorem _root_.solution : GlobalTheory.ThK.KP → GlobalTheory.ThK.SoDecay := by
  first | exact @GlobalTheory.ThKSoDecay.soDecay | exact GlobalTheory.ThKSoDecay.soDecay | (intros; apply GlobalTheory.ThKSoDecay.soDecay <;> assumption)
end _root_.GlobalTheory.T
