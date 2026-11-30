-- Prove2me | solution 1 for GlobalTheory.IwConst.measurableSet_slab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:31:46.594522+00:00
-- url     : https://prove2.me/submissions/4ef8a4a2-8190-4f98-9bad-e2aa392569b3

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Theorems.hex_fd.hex_5e.Thm_GlobalTheory_IwConst_continuous_len
import Theorems.hex_4b.hex_a8.Thm_GlobalTheory_IwConst_continuous_nrm_uMat
import Theorems.hex_f3.hex_b8.Thm_GlobalTheory_IwConst_continuous_crd_uMat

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
theorem _root_.solution (ε : Fin n → Bool) (E : Fin d → Matrix (Fin n) (Fin n) ℂ) (ρ r : ℝ) :
    MeasurableSet (slab ε E ρ r) := (isOpen_lt (continuous_nrm_uMat ε) continuous_const).measurableSet.inter
    (isClosed_le (continuous_len.comp (continuous_crd_uMat ε E)) continuous_const).measurableSet
end GlobalTheory.IwConst
