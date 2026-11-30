-- Prove2me | solution 1 for GlobalTheory.IwConst.continuous_nrm_uMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:06:27.916037+00:00
-- url     : https://prove2.me/submissions/524d1a44-c904-4504-9156-bb6ca6221640

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Theorems.hex_d5.hex_07.Thm_GlobalTheory_IwConst_continuous_nrm
import Theorems.hex_11.hex_f4.Thm_GlobalTheory_FlagLeviGroup_continuous_uMat
import Theorems.hex_dd.hex_60.Thm_GlobalTheory_GaugeConst_continuous_uMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.IwConst
variable {n d : ℕ}
namespace GlobalTheory.IwConst
theorem _root_.solution (ε : Fin n → Bool) : Continuous fun g : Formalism.REAL.UJ ε => nrm (uMat g - 1) := continuous_nrm.comp (GlobalTheory.FlagLeviGroup.continuous_uMat.sub continuous_const)
end GlobalTheory.IwConst
