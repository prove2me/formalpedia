-- Prove2me | solution 1 for GlobalTheory.T.lastSeeSawDatum_of_vacua_is_vacuum_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T00:02:50.505231+00:00
-- url     : https://prove2.me/submissions/0f27bea2-2b1e-4aa4-9ff1-d245908cf294

import Mathlib
import Definitions.hex_23.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumOfVacuaIsVacuumBoth
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_61.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumOfVacuaIsVacuumBothStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_22.hex_27.Thm_GlobalTheory_LastVacPf_lastVac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, GlobalTheory.FinPl.LastVac D := by
  first | exact @GlobalTheory.LastVacPf.lastVac | exact GlobalTheory.LastVacPf.lastVac | (intros; apply GlobalTheory.LastVacPf.lastVac <;> assumption)
end _root_.GlobalTheory.T
