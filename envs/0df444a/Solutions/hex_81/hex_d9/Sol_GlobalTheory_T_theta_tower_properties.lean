-- Prove2me | solution 1 for GlobalTheory.T.theta_tower_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:44:18.713394+00:00
-- url     : https://prove2.me/submissions/ef24aa72-eed2-41ad-8453-e852b62c3072

import Mathlib
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTowerProperties
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTowerPropertiesStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_10.hex_17.Thm_GlobalTheory_ThK_towerA_and_towerB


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
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.ThK.TowerA ∧ GlobalTheory.ThK.TowerB := by
  first | exact @GlobalTheory.ThK.towerA_and_towerB | exact GlobalTheory.ThK.towerA_and_towerB | (intros; apply GlobalTheory.ThK.towerA_and_towerB <;> assumption)
end _root_.GlobalTheory.T
