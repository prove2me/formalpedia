-- Prove2me | solution 1 for GlobalTheory.SW.DblPair.cplx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:57:08.812878+00:00
-- url     : https://prove2.me/submissions/ab7e570d-aff1-46b8-9a04-103f93ac267a

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MapConjInv
import Theorems.hex_dc.hex_70.Thm_GlobalTheory_SW_DblPair_den_eq
import Theorems.hex_64.hex_71.Thm_GlobalTheory_SW_DblPair_num_eq
import Theorems.hex_82.hex_45.Thm_P2M_GlobalTheory_SW_DblPair_den__eq_15aa2e8eebd6
import Theorems.hex_46.hex_07.Thm_GlobalTheory_SW_DblPair_lin_act
import Theorems.hex_7b.hex_6c.Thm_GlobalTheory_SW_DblPair_anti_act
import Theorems.hex_a3.hex_e6.Thm_GlobalTheory_SW_DblPair_comm_proj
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
theorem _root_.solution (hP : P * P = P) (hPt : Pᵀ = P) (hGh : Gᴴ = G) (hG : G * Gi = 1) (hc : c ≠ 0)
    (hc' : star c = -c) (hx₁ : x₁.det ≠ 0) (hx₂ : x₂.det ≠ 0) (h₁ : g₁ * u₁ = 1)
    (h₂ : g₂ * u₂ = 1) (hg₁ : g₁ᵀ * G * g₁.map conj = G) (hg₂ : g₂ᵀ * G * g₂.map conj = G)
    (hL : (lin G P x₁ x₂).det ≠ 0) (hA : (anti G P x₁ x₂).det ≠ 0)
    {S Z : Matrix (Fin r) (Fin r) ℂ}
    (hS : S = (lin G P x₁ x₂)⁻¹ * (1 - (2 : ℂ) • P) * lin G P x₁ x₂) (hZ : Z = c • (Sᵀ * G)) :
    ∃ M M' : Matrix (Fin r) (Fin r) ℂ, lin G P (g₁ * x₁) (g₂ * x₂) = lin G P x₁ x₂ * M ∧
      anti G P (g₁ * x₁) (g₂ * x₂) = anti G P x₁ x₂ * M' ∧
      ((2 * c)⁻¹ • (Gi * (u₁ᵀ - u₂ᵀ))) * Z + (2 : ℂ)⁻¹ • (Gi * (u₁ᵀ + u₂ᵀ) * G) = Gi * Mᵀ * G ∧
      Z * ((2 * c)⁻¹ • (Gi * (u₁ᵀ - u₂ᵀ)))ᴴ + ((2 : ℂ)⁻¹ • (Gi * (u₁ᵀ + u₂ᵀ) * G))ᴴ =
        G * M' * Gi ∧
      ((2 : ℂ)⁻¹ • (u₁ᵀ + u₂ᵀ)) * Z + (c / 2) • ((u₁ᵀ - u₂ᵀ) * G) = c • ((S * M)ᵀ * G) := by
  have hG' : Gi * G = 1 := mul_eq_one_comm.1 hG
  have hcm := comm_proj hP hPt hG hx₁ hx₂
  rw [lin_act hP h₁ h₂ hg₂, anti_act hP h₁ h₂ hg₁]
  generalize lin G P x₁ x₂ = L at *
  generalize anti G P x₁ x₂ = A at *
  have l1 : L * L⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit hL)
  have l2 : L⁻¹ * L = 1 := nonsing_inv_mul _ (Ne.isUnit hL)
  have a1 : A * A⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit hA)
  have a2 : A⁻¹ * A = 1 := nonsing_inv_mul _ (Ne.isUnit hA)
  have hGih : Giᴴ = Gi := by
    have : Giᴴ * G = 1 := by rw [← hGh, ← conjTranspose_mul, hG, conjTranspose_one]
    calc Giᴴ = Giᴴ * (G * Gi) := by rw [hG, Matrix.mul_one]
      _ = Gi := by rw [← Matrix.mul_assoc, this, Matrix.one_mul]
  set p := L⁻¹ * P * L with hp
  set p' := A⁻¹ * P * A with hp'
  have hS' : S = 1 - (2 : ℂ) • p := by
    rw [hS, hp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, l2, Matrix.mul_smul,
      Matrix.smul_mul]
  have hpp : p * p = p := by
    calc p * p = L⁻¹ * P * (L * L⁻¹) * P * L := by simp only [hp, Matrix.mul_assoc]
      _ = p := by rw [l1, Matrix.mul_one, Matrix.mul_assoc L⁻¹, hP]
  have hLp : L * p = P * L := by rw [hp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, l1, Matrix.one_mul]
  have hAp : A * p' = P * A := by
    rw [hp', ← Matrix.mul_assoc, ← Matrix.mul_assoc, a1, Matrix.one_mul]
  have hrel : pᵀ * G = G * p' := by
    have t : Lᵀ * L⁻¹ᵀ = 1 := by rw [← transpose_mul, l2, transpose_one]
    calc pᵀ * G = G * (A⁻¹ * A) * Gi * (Lᵀ * P * L⁻¹ᵀ * G) := by
          rw [a2, Matrix.mul_one, hG, Matrix.one_mul, hp, transpose_mul, transpose_mul, hPt]
          simp only [Matrix.mul_assoc]
      _ = G * A⁻¹ * (A * Gi * Lᵀ * P) * L⁻¹ᵀ * G := by simp only [Matrix.mul_assoc]
      _ = G * (A⁻¹ * P * A) * (Gi * (Lᵀ * L⁻¹ᵀ) * G) := by rw [hcm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [t, Matrix.mul_one, hG', Matrix.mul_one]
  have hSt : Sᵀ = 1 - (2 : ℂ) • pᵀ := by rw [hS', transpose_sub, transpose_one, transpose_smul]
  refine ⟨p * u₂ + (1 - p) * u₁, p' * u₁.map conj + (1 - p') * u₂.map conj, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hLp,
      Matrix.mul_one, Matrix.one_mul]
  · simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hAp,
      Matrix.mul_one, Matrix.one_mul]
  · rw [hZ, hSt, den_eq _ _ _ hc]
    simp only [transpose_add, transpose_mul, transpose_sub, transpose_one]
  · have k : ∀ u : Matrix (Fin r) (Fin r) ℂ, uᵀᴴ = u.map conj := fun u => by ext; simp
    have e : (1 - (2 : ℂ) • pᵀ) * G = G * (1 - (2 : ℂ) • p') := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hrel, Matrix.one_mul,
        Matrix.mul_one]
    rw [hZ, hSt, e, ← den'_eq _ _ _ hc]
    simp only [conjTranspose_smul, conjTranspose_mul, conjTranspose_add, conjTranspose_sub, k, hGh,
      hGih, star_inv₀, star_mul', hc', star_ofNat]
  · have e : S * (p * u₂ + (1 - p) * u₁) = (1 - p) * u₁ - p * u₂ := by
      rw [hS']
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hpp,
        Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul]
      module
    rw [hZ, hSt, num_eq, e]
    simp only [transpose_mul, transpose_sub, transpose_one]
end GlobalTheory.SW.DblPair
