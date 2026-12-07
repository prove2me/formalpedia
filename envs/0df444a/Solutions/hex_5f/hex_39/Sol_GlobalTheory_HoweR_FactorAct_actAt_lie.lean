-- Prove2me | solution 1 for GlobalTheory.HoweR.FactorAct.actAt_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:01:08.724692+00:00
-- url     : https://prove2.me/submissions/fcb5c426-975f-4637-b4da-d43141669b35

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_48.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyBlockUnitaryOfISupIntertwinerRangeStatement
import Definitions.hex_51.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGoodGlRepPiTensorActionAtFactorAndCommute
import Theorems.hex_49.hex_ad.Thm_P2M_GlobalTheory_HoweR_FactorAct_atPl_mul__87dcf0934087
import Theorems.hex_ae.hex_a3.Thm_P2M_GlobalTheory_HoweR_FactorAct_atPl_sub__854fd586c301
import Theorems.hex_d3.hex_2f.Thm_GlobalTheory_HoweR_actAt_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.FactorAct
variable {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
variable {p q : ℕ}
namespace GlobalTheory.HoweR.FactorAct
theorem _root_.solution (w : T) {a : Mat p q →ₗ[ℂ] Module.End ℂ (V w)} (h : IsLieAct a) : IsLieAct (actAt w a) := by
  intro X Y
  rw [actAt_apply, actAt_apply, actAt_apply, h X Y, atPl_sub', atPl_mul', atPl_mul']
end GlobalTheory.HoweR.FactorAct
