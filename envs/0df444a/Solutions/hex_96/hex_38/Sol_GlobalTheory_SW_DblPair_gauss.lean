-- Prove2me | solution 1 for GlobalTheory.SW.DblPair.gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:58:44.239458+00:00
-- url     : https://prove2.me/submissions/5163276d-9127-40ad-b89e-62d838a8fd77

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MapConjInv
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
theorem _root_.solution {C D Z Y' : Matrix (Fin r) (Fin r) ℂ} (h : C * Dᴴ = D * Cᴴ)
    (hQ : (C * Z + D).det ≠ 0) (hQ' : (Z * Cᴴ + Dᴴ).det ≠ 0) (hY : (imH Z).det ≠ 0)
    (hI : (C * Z + D)ᴴ * Y' * (C * Z + D) = imH Z) :
    (C * Z + D)⁻¹ * Y'⁻¹ * (Z * Cᴴ + Dᴴ)⁻¹ + (2 * I) • ((C * Z + D)⁻¹ * C) = (imH Z)⁻¹ := by
  have e1 : (C * Z + D)ᴴ = (Z * Cᴴ + Dᴴ) - (2 * I) • (imH Z * Cᴴ) := by
    have : (2 * I) * (2 * I)⁻¹ = 1 := mul_inv_cancel₀ (by simp)
    rw [imH, Matrix.smul_mul, smul_smul, this, one_smul, conjTranspose_add, conjTranspose_mul,
      Matrix.sub_mul]
    abel
  have e2 : (C * Z + D) * Cᴴ = C * (Z * Cᴴ + Dᴴ) := by
    rw [Matrix.add_mul, Matrix.mul_add, h, Matrix.mul_assoc]
  have hQh : (C * Z + D)ᴴ.det ≠ 0 := by rw [det_conjTranspose]; simpa using hQ
  generalize C * Z + D = Q at *
  generalize Z * Cᴴ + Dᴴ = Q' at *
  generalize imH Z = Y at *
  have e3 : Q⁻¹ * Y'⁻¹ = Y⁻¹ * Qᴴ := by
    rw [← hI, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc,
      nonsing_inv_mul _ (Ne.isUnit hQh), Matrix.mul_one]
  have e4 : Cᴴ * Q'⁻¹ = Q⁻¹ * C := by
    calc _ = Q⁻¹ * (Q * Cᴴ) * Q'⁻¹ := by
          rw [← Matrix.mul_assoc Q⁻¹, nonsing_inv_mul _ (Ne.isUnit hQ), Matrix.one_mul]
      _ = _ := by
          rw [e2, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit hQ'),
            Matrix.mul_one]
  rw [e3, e1, Matrix.mul_assoc, Matrix.sub_mul, mul_nonsing_inv _ (Ne.isUnit hQ'), Matrix.smul_mul,
    Matrix.mul_assoc, e4, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
    nonsing_inv_mul _ (Ne.isUnit hY), Matrix.one_mul, sub_add_cancel]
end GlobalTheory.SW.DblPair
