-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Irr.eta_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:40.524483+00:00
-- url     : https://prove2.me/submissions/7ce08526-89fd-4f4c-803f-031565c8e86f

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNonzeroAtOneStatement
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesZeroOfCoordinateZeroStatement
import Definitions.hex_8d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesCoordinateLocallyConstantStatement
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesCoordinateNearInfinityStatement
import Definitions.hex_cf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNoInvariantStatement
import Definitions.hex_2d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationDilationStableRadialElementStatement
import Definitions.hex_34.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RadialElementDifferenceExistsStatement
import Definitions.hex_73.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceSpanLeStableSubspaceStatement
import Definitions.hex_09.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateDifferenceMemSpanStatement
import Definitions.hex_ff.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpanStatement
import Definitions.hex_0a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesIrreducibleUnram
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_SmGL_absPow_add
import Theorems.hex_4d.hex_4f.Thm_GlobalTheory_SmGL_absPow_neg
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PrinTwo
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Irr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.Irr
theorem _root_.solution (μ₁ μ₂ : kˣ →* ℂˣ) (a : kˣ) :
    bchar μ₁ μ₂ a⁻¹ a * ((absPow k 1 (a⁻¹ * a⁻¹) : ℂˣ) : ℂ)⁻¹ = (((μ₂ * absPow k 1) a / μ₁ a : ℂˣ) : ℂ) := by
  have h1 : absPow k 1 = absPow k (1 / 2) * absPow k (1 / 2) := by rw [← absPow_add]; norm_num
  have h2 : absPow k (-1 / 2) = (absPow k (1 / 2))⁻¹ := by rw [neg_div, absPow_neg]
  simp only [bchar, h1, h2, MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv, Units.val_mul,
    Units.val_inv_eq_inv_val, Units.val_div_eq_div_val]
  have e1 : ((μ₁ a : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have e2 : ((absPow k (1 / 2) a : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  field_simp
end GlobalTheory.PrinTwo.Irr
