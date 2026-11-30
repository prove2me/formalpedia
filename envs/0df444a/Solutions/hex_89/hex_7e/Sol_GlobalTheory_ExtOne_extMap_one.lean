-- Prove2me | solution 1 for GlobalTheory.ExtOne.extMap_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:28:07.221795+00:00
-- url     : https://prove2.me/submissions/5bd84fd3-382c-43f9-beee-bc73683c29e3

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOne
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_ExtOne_genProd_one
import Theorems.hex_f9.hex_ec.Thm_GlobalTheory_TorsionForm_extMap_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.ExtOne
namespace GlobalTheory.ExtOne
theorem _root_.solution : ∀ {m : ℕ}, extMap (1 : Matrix (Fin m) (Fin m) ℂ) = ContinuousLinearMap.id ℂ (Ext m) := by
  intro m
  ext1 w
  rw [extMap_apply, ContinuousLinearMap.id_apply]
  funext T
  simp [genProd_one, Finset.sum_apply, Pi.single_apply]
end GlobalTheory.ExtOne
