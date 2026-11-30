-- Prove2me | solution 1 for GlobalTheory.BlockReps.stable_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:14:21.252739+00:00
-- url     : https://prove2.me/submissions/ece90d7f-fe6b-4454-bd67-3fc9db450524

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Theorems.hex_85.hex_40.Thm_GlobalTheory_BlockReps_casK_comm
import Theorems.hex_5e.hex_82.Thm_GlobalTheory_TensorHW_kc_ind


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.TensorHW
noncomputable section
open GlobalTheory GlobalTheory.BlockReps
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {act : Mat p q →ₗ[ℂ] Module.End ℂ V}
namespace GlobalTheory.BlockReps
theorem _root_.solution (hL : IsKLieAct act) (c : ℂ) (n : ℕ) :
    KStable act (LinearMap.ker ((casK act - c • 1) ^ n)) := by
  intro Z hZ w hw
  refine kc_ind act _ w (fun a b hab => ?_) hZ
  have : Commute (act (Eab a b)) ((casK act - c • 1) ^ n) :=
    ((casK_comm hL hab).sub_right ((Commute.one_right _).smul_right c)).pow_right n
  rw [LinearMap.mem_ker] at hw ⊢
  rw [← Module.End.mul_apply, ← this.eq, Module.End.mul_apply, hw, map_zero]
end GlobalTheory.BlockReps
