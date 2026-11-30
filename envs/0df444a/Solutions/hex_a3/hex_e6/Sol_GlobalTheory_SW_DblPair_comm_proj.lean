-- Prove2me | solution 1 for GlobalTheory.SW.DblPair.comm_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:58:34.142334+00:00
-- url     : https://prove2.me/submissions/253e1170-1233-4d78-9e5a-e6f0ce45d5a7

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MapConjInv
import Theorems.hex_11.hex_c4.Thm_GlobalTheory_SW_DblPair_map_conj_inv
import Theorems.hex_8e.hex_97.Thm_GlobalTheory_SW_DblPair_proj_parts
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
variable {r : ℕ}
variable {G Gi P x₁ x₂ g₁ g₂ u₁ u₂ : Matrix (Fin r) (Fin r) ℂ} {c : ℂ}
namespace GlobalTheory.SW.DblPair
theorem _root_.solution (hP : P * P = P) (hPt : Pᵀ = P) (hG : G * Gi = 1) (hx₁ : x₁.det ≠ 0)
    (hx₂ : x₂.det ≠ 0) :
    anti G P x₁ x₂ * Gi * (lin G P x₁ x₂)ᵀ * P = P * (anti G P x₁ x₂ * Gi * (lin G P x₁ x₂)ᵀ) := by
  have hG' : Gi * G = 1 := mul_eq_one_comm.1 hG
  have e1 : x₁ᵀ * x₁⁻¹ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ (Ne.isUnit hx₁), transpose_one]
  have e2 : x₂⁻¹.map conj * x₂.map conj = 1 := map_conj_inv (nonsing_inv_mul _ (Ne.isUnit hx₂))
  have a1 : (lin G P x₁ x₂)ᵀ * P = G * x₂.map conj * P := by
    rw [← hPt, ← transpose_mul, hPt, lin, (proj_parts hP _ _).1, transpose_mul, hPt,
      transpose_transpose]
  have a2 : P * anti G P x₁ x₂ = P * (x₁ᵀ * G) := (proj_parts hP _ _).1
  have l : anti G P x₁ x₂ * Gi * (lin G P x₁ x₂)ᵀ * P = P * x₁ᵀ * G * x₂.map conj * P := by
    rw [Matrix.mul_assoc, a1, Matrix.mul_assoc, ← Matrix.mul_assoc Gi, ← Matrix.mul_assoc Gi, hG',
      Matrix.one_mul, anti, Matrix.add_mul, Matrix.mul_assoc (1 - P), ← Matrix.mul_assoc (map _ _),
      e2, Matrix.one_mul, Matrix.sub_mul, hP, Matrix.one_mul, sub_self, add_zero]
    simp only [Matrix.mul_assoc]
  rw [l, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a2, Matrix.mul_assoc P (x₁ᵀ * G),
    Matrix.mul_assoc x₁ᵀ G Gi, hG, Matrix.mul_one, lin, transpose_add, transpose_mul, transpose_mul (1 - P),
    transpose_sub, transpose_one, hPt, transpose_transpose, Matrix.mul_add, Matrix.mul_assoc P x₁ᵀ (x₁⁻¹ᵀ * _),
    ← Matrix.mul_assoc x₁ᵀ x₁⁻¹ᵀ, e1, Matrix.one_mul, Matrix.mul_sub, hP, Matrix.mul_one, sub_self, add_zero]
  simp only [Matrix.mul_assoc]
end GlobalTheory.SW.DblPair
