-- Prove2me | solution 1 for GlobalTheory.T.twistFiniteDatum_theta_at_levelPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T00:59:46.308141+00:00
-- url     : https://prove2.me/submissions/d52f631c-a862-42f0-a85b-ceeb7cdd1dec

import Mathlib
import Definitions.hex_f8.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistFiniteDatumThetaAtLevelPrime
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_b3.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistFiniteDatumThetaAtLevelPrimeStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_79.hex_e2.Thm_P2M_GlobalTheory_AdForm_twVec__040bf8b9805b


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
theorem _root_.solution : GlobalTheory.AdForm.TwVec' := by
  first | exact @GlobalTheory.AdForm.twVec' | exact GlobalTheory.AdForm.twVec' | (intros; apply GlobalTheory.AdForm.twVec' <;> assumption)
end _root_.GlobalTheory.T
