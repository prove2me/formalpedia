-- Prove2me | solution 1 for GlobalTheory.T.standardPairs_exist_at_levelPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T00:12:25.011781+00:00
-- url     : https://prove2.me/submissions/a8100143-ed5b-48ec-ba53-496a8c85762a

import Mathlib
import Definitions.hex_88.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardPairsExistAtLevelPrime
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_e1.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardPairsExistAtLevelPrimeStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_64.hex_d7.Thm_P2M_GlobalTheory_AdForm_StdExProof_stdEx__9d6b2e189c4e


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
theorem _root_.solution : GlobalTheory.AdForm.StdEx' := by
  first | exact @GlobalTheory.AdForm.StdExProof.stdEx' | exact GlobalTheory.AdForm.StdExProof.stdEx' | (intros; apply GlobalTheory.AdForm.StdExProof.stdEx' <;> assumption)
end _root_.GlobalTheory.T
