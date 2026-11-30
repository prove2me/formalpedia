-- Prove2me | solution 1 for GlobalTheory.SW.DblPair.iota_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:09:41.352544+00:00
-- url     : https://prove2.me/submissions/363f2b9d-eff3-4c80-8276-68a2d0e8f3a5

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MapConjInv
import Theorems.hex_a3.hex_0e.Thm_GlobalTheory_SW_DblPair_dblT_left
import Theorems.hex_d9.hex_8f.Thm_GlobalTheory_SW_DblPair_ccT_blocks
import Theorems.hex_c9.hex_eb.Thm_GlobalTheory_SW_DblPair_dblT_form
import Theorems.hex_b3.hex_43.Thm_GlobalTheory_SW_DblPair_un_inv
import Theorems.hex_82.hex_64.Thm_GlobalTheory_SW_Base_ccT_ccT
import Theorems.hex_4e.hex_fd.Thm_GlobalTheory_SW_Base_ccT_mul
import Theorems.hex_78.hex_50.Thm_GlobalTheory_SW_Base_ccT_one
import Theorems.hex_ec.hex_3f.Thm_GlobalTheory_SW_HAct_ccT_ccT
import Theorems.hex_58.hex_bb.Thm_GlobalTheory_SW_HAct_ccT_mul
import Theorems.hex_ae.hex_f7.Thm_GlobalTheory_SW_HAct_ccT_one
import Theorems.hex_c7.hex_11.Thm_GlobalTheory_SW_HAct_group_part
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.SW.DblPair
theorem _root_.solution {γ₁ γ₂ : GL (Fin r) E} (h₁ : IsUn X γ₁) (h₂ : IsUn X γ₂) :
    iota X γ₁ γ₂ ∈ UU E r := by
  have hT : (dblT X)⁻¹ * dblT X = 1 := by
    rw [Matrix.inv_eq_left_inv (dblT_left X)]; exact dblT_left X
  have z : ccT (0 : Matrix (Fin r) (Fin r) E) = 0 := by ext; simp [ccT, cc]
  have hH : Matrix.fromBlocks (γ₁⁻¹).1ᵀ 0 0 (γ₂⁻¹).1ᵀ *
      (dblT X * Matrix.J (Fin r) E * ccT (dblT X)) *
      ccT (Matrix.fromBlocks (γ₁⁻¹).1ᵀ 0 0 (γ₂⁻¹).1ᵀ) =
      dblT X * Matrix.J (Fin r) E * ccT (dblT X) := by
    rw [dblT_form, ccT_blocks, z, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, un_inv X h₁, un_inv X h₂,
      smul_zero, neg_zero]
  have h : ccT (iota X γ₁ γ₂) ∈ UU E r := by
    change ccT (ccT _) * _ * _ = _
    rw [HAct.ccT_ccT, iota, HAct.ccT_mul, HAct.ccT_mul]
    calc _ = (dblT X)⁻¹ * (Matrix.fromBlocks (γ₁⁻¹).1ᵀ 0 0 (γ₂⁻¹).1ᵀ *
          (dblT X * Matrix.J (Fin r) E * ccT (dblT X)) *
          ccT (Matrix.fromBlocks (γ₁⁻¹).1ᵀ 0 0 (γ₂⁻¹).1ᵀ)) * ccT (dblT X)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = ((dblT X)⁻¹ * dblT X) * Matrix.J (Fin r) E * ccT ((dblT X)⁻¹ * dblT X) := by
            rw [hH]; simp only [HAct.ccT_mul, Matrix.mul_assoc]
      _ = _ := by rw [hT, HAct.ccT_one, Matrix.one_mul, Matrix.mul_one]
  have := (HAct.group_part h).2.2.1
  rwa [HAct.ccT_ccT] at this
end GlobalTheory.SW.DblPair
