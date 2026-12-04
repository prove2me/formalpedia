-- Prove2me | solution 1 for GlobalTheory.SW.KernSym.expM_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:09:03.200148+00:00
-- url     : https://prove2.me/submissions/9598563b-aa04-40fc-986d-aa3c7f25e765

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Theorems.hex_88.hex_ce.Thm_GlobalTheory_SW_KernSym_cj_cj
import Theorems.hex_ac.hex_47.Thm_GlobalTheory_SW_KernSym_conjTranspose_eq
import Theorems.hex_bd.hex_b4.Thm_GlobalTheory_SW_KernSym_cj_inv
import Theorems.hex_bf.hex_22.Thm_GlobalTheory_SW_KernSym_imH_conj
import Theorems.hex_d3.hex_68.Thm_GlobalTheory_SW_KernSym_det_mul_det_cj
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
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
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSym
noncomputable section
variable {r : ℕ}
local notation "Mat" => Matrix (Fin r) (Fin r) ℂ
namespace GlobalTheory.SW.KernSym
theorem _root_.solution (κ : ℂ) {G U : Mat} (S A B : Mat) (hG : G.det ≠ 0) (hU : Uᵀ * G * cj U = G) :
    expM κ G S (A * U⁻¹) (B * (cj U)⁻¹) = expM κ G S A B := by
  have hd := det_mul_det_cj hG hU
  have h1 : IsUnit U.det := IsUnit.of_mul_eq_one _ hd
  have h2 : IsUnit (cj U).det := IsUnit.of_mul_eq_one_right _ hd
  have h3 : Uᵀ * G = G * (cj U)⁻¹ := by
    conv_rhs => rw [← hU, mul_nonsing_inv_cancel_right _ _ h2]
  have h4 : ((cj U)⁻¹)ᴴ = U⁻¹ᵀ := by rw [conjTranspose_eq, cj_inv, cj_cj]
  have h5 : ptZ κ G S (A * U⁻¹) = ((cj U)⁻¹)ᴴ * ptZ κ G S A * (cj U)⁻¹ := by
    simp only [ptZ, h4, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ h1, transpose_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, h3]
  have h6 (M : Mat) : Uᵀ * (G * (cj U * M)) = G * M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU]
  rw [expM, h5, imH_conj]
  simp only [expM, h4, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ h1,
    nonsing_inv_nonsing_inv _ h2, transpose_mul, ← transpose_nonsing_inv, Matrix.mul_assoc, h6]
end GlobalTheory.SW.KernSym
