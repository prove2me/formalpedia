-- Prove2me | solution 1 for GlobalTheory.ExtFunctor.extMap_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:40:43.453609+00:00
-- url     : https://prove2.me/submissions/0fc65f89-e2d4-4be3-bd1d-9ab75420480f

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Theorems.hex_4c.hex_1f.Thm_GlobalTheory_ExtFunctor_key
import Theorems.hex_8a.hex_eb.Thm_GlobalTheory_ExtFunctor_wedge_single
import Theorems.hex_03.hex_03.Thm_GlobalTheory_ExtFunctor_extMap_single
import Theorems.hex_37.hex_42.Thm_GlobalTheory_TorsionForm_sgn_mul_self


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
noncomputable section
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.ExtFunctor
theorem _root_.solution (φ : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) (w : Ext m) :
    extMap φ (wedge i w) = wedgeVec (φ i) (extMap φ w) := by
  have h : (extMap φ).toLinearMap ∘ₗ wedgeLin i = wedgeVec (φ i) ∘ₗ (extMap φ).toLinearMap := by
    refine (Pi.basisFun ℂ (Finset (Fin m))).ext fun S => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Pi.basisFun_apply, ContinuousLinearMap.coe_coe]
    rw [show wedgeLin i (Pi.single S 1) = wedge i (Pi.single S 1) from rfl, wedge_single, extMap_single]
    by_cases hS : i ∈ S
    · rw [if_pos hS, map_zero, (key φ S i).1 hS]
    · rw [if_neg hS, map_smul, extMap_single, (key φ S i).2 hS, smul_smul, sgn_mul_self, one_smul]
  exact LinearMap.congr_fun h w
end GlobalTheory.ExtFunctor
