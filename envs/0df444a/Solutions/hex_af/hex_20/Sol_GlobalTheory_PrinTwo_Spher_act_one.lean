-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Spher.act_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:46.635091+00:00
-- url     : https://prove2.me/submissions/03d305b8-2207-436c-9408-3242df860f7a

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNonzeroAtOne
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrinTwo.bchar_one
attribute [local simp] GlobalTheory.PrinTwo.coordL_apply
attribute [local simp] GlobalTheory.PrinTwo.evL_apply
attribute [local simp] GlobalTheory.PrinTwo.val_bor
attribute [local simp] GlobalTheory.PrinTwo.val_nL
attribute [local simp] GlobalTheory.PrinTwo.val_nU
attribute [local simp] GlobalTheory.PrinTwo.val_tD
attribute [local simp] GlobalTheory.PrinTwo.val_wE



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Spher
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
local notation "E₂" => two (stdSum (rfl : 1 + 1 = 1 + 1))
namespace GlobalTheory.PrinTwo.Spher
theorem _root_.solution (μ₁ μ₂ : kˣ →* ℂˣ) (p : parab k E₂) :
    ((twist ((extTensor (detRep (Fin 1) μ₁) (detRep (Fin 1) μ₂)).comp
        (leviTwo k (Fin 1) (Fin 1)).symm.toMonoidHom) (deltaHalf k (Two (Fin 1) (Fin 1)))).comp
      (leviProj k E₂)) p ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
    (leftChar μ₁ μ₂ p : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by
  show (deltaHalf k (Two (Fin 1) (Fin 1)) (leviProj k _ p) : ℂ) •
    extTensor (detRep (Fin 1) μ₁) (detRep (Fin 1) μ₂)
      ((leviTwo k (Fin 1) (Fin 1)).symm (leviProj k _ p)) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = _
  rw [extTensor_tmul]
  simp only [detRep, ofChar_apply, detChar_apply]
  rw [show ∀ a c : ℂ, a ⊗ₜ[ℂ] c = (a * c) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) from fun a c => by
    rw [mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one],
    smul_smul]
  congr 1
  simp only [leftChar, MonoidHom.mul_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply, detChar_apply,
    Units.val_mul, mul_one]
  rw [← mul_assoc]
  rfl
end GlobalTheory.PrinTwo.Spher
