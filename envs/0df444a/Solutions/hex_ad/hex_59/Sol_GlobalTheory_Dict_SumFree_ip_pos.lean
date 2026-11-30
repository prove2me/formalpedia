-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.ip_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:21.58134+00:00
-- url     : https://prove2.me/submissions/5d29f543-4e07-4a5d-b397-cd3e77056296

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_03.hex_22.Thm_GlobalTheory_Dict_SumFree_ip_unitv
import Theorems.hex_84.hex_4a.Thm_GlobalTheory_Dict_ProjProj_proj_proj
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_SW_Base_stdL_mem_Vset
import Theorems.hex_c5.hex_b3.Thm_GlobalTheory_SW_RecSum_isVac_unitv
import Theorems.hex_4e.hex_e5.Thm_GlobalTheory_SW_TensVac_ip_smul_left
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_b8.hex_64.Thm_GlobalTheory_SW_TensVac_vacua
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SumFree
open GlobalTheory.SW.TensLat GlobalTheory.SW.RecSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas)
  (he : Even n)
include idx hs he
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution {D : SW.Level X} {Λ' Λ'' : Lt E n} (hΛ' : Λ' ∈ Vset E n 1) (hΛ'' : Λ'' ∈ Vset E n 1)
    {S : Lt E r} (hS : SelfD X S) {v₀ : TF n g} (h0 : IsVac X bas D.w (tens (stdL E n) S) v₀)
    (h : tens Λ' S ≤ (tens Λ' S ⊓ tens (stdL E n) S) ⊔ (tens Λ' S ⊓ tens Λ'' S)) :
    (tens Λ'' S).relIndex (tens Λ' S) ≠ 0 ∧
      SW.ip (unitv (projA X bas D.w (tens Λ' S) v₀)) (unitv (projA X bas D.w (tens Λ'' S) v₀)) =
        (Real.sqrt (((tens Λ'' S).relIndex (tens Λ' S) : ℝ)⁻¹) : ℝ) := by
  have hv' := isVac_unitv idx hs he hΛ' hS h0
  have hv'' := isVac_unitv idx hs he hΛ'' hS h0
  obtain ⟨a, ha, ha'⟩ := ip_unitv idx hs he hΛ' hS h0
  obtain ⟨b, hb, hb'⟩ := ip_unitv idx hs he hΛ'' hS h0
  have h1 := ProjProj.proj_proj E r X g bas idx n hs he D.w D.w_int D.w_tr S S S hS hS hS _
    (Base.stdL_mem_Vset n 1) _ hΛ' _ hΛ'' h v₀ h0
  have h2 := (TensVac.vacua E r X g bas idx n hs he D.w D.w_int D.w_tr S hS 1 _ hΛ').2.2.2 S hS _
    hΛ'' _ _ hv' hv''
  generalize unitv (projA X bas D.w (tens Λ' S) v₀) = v' at *
  generalize unitv (projA X bas D.w (tens Λ'' S) v₀) = v'' at *
  rw [ha', hb', (TensVac.vacua E r X g bas idx n hs he D.w D.w_int D.w_tr S hS 1 _ hΛ'').2.2.1 _
    (TensVac.sb_smul _ hv'.1) _ hv'', TensVac.ip_smul_left _ hv'.1 hv''.1] at h1
  have h3 := congrArg (SW.ip · v'') h1
  simp only [TensVac.ip_smul_left _ hv''.1 hv''.1, hv''.2.1, mul_one] at h3
  have h4 : SW.ip v' v'' = ((b / a : ℝ) : ℂ) := by
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    push_cast
    rw [← h3, mul_div_cancel_left₀ _ this]
  rw [h4, Complex.norm_real, Real.norm_of_nonneg (div_pos hb ha).le] at h2
  refine ⟨fun h => by simp [h] at h2, ?_⟩
  rw [h4, ← eq_inv_of_mul_eq_one_right h2, Real.sqrt_sq (div_pos hb ha).le]
end GlobalTheory.Dict.SumFree
