-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Spher.leftChar_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:05:07.655702+00:00
-- url     : https://prove2.me/submissions/0fc07eb8-c523-4d44-829e-01291b40f9a1

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNonzeroAtOne
import Theorems.hex_88.hex_76.Thm_GlobalTheory_PrinTwo_Spher_valuation_det_leviProj
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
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
theorem _root_.solution {μ₁ μ₂ : kˣ →* ℂˣ} (h₁ : IsUnram μ₁) (h₂ : IsUnram μ₂) (p : parab k E₂)
    (hp : (p : GL (Fin (1 + 1)) k) ∈ KO k (Fin (1 + 1))) : leftChar μ₁ μ₂ p = 1 := by
  simp only [leftChar, MonoidHom.mul_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply, detChar_apply,
    deltaHalf_apply, Fintype.prod_bool]
  rw [isUnram_absPow k _ _ (valuation_det_leviProj p hp true),
    isUnram_absPow k _ _ (valuation_det_leviProj p hp false), h₁ _ (valuation_det_leviProj p hp false),
    h₂ _ (valuation_det_leviProj p hp true)]
  simp
end GlobalTheory.PrinTwo.Spher
