-- Prove2me | solution 1 for GlobalTheory.ThFr.dot_imInv_chgSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:47:21.544255+00:00
-- url     : https://prove2.me/submissions/49fcaa26-891d-4eb0-9130-9ef7126f91a8

import Mathlib
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_7c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceFiniteIndex
import Definitions.hex_11.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChangeOfNormalisation
import Definitions.hex_2f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_EntireEqZeroOrEqZeroOfMulEqZero
import Definitions.hex_2c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FromBlocksMapIntCastMemSymplecticGroup
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_16.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsProportionalOfSqLaw
import Theorems.hex_6f.hex_3a.Thm_GlobalTheory_ThFr_chgSp_mem
import Theorems.hex_08.hex_a6.Thm_GlobalTheory_ThFr_period_chgSp
import Theorems.hex_97.hex_d3.Thm_GlobalTheory_CanTh_imInv_eq_inv_map
import Theorems.hex_00.hex_1b.Thm_GlobalTheory_CanTh_imInv_mul
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_41.hex_94.Thm_GlobalTheory_ThFr_tauMat_im_posDef
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_7d.hex_ef.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Key_Chi_blk_conjTranspose___9b0f0f02ddc5
import Theorems.hex_0d.hex_aa.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Key_Chi_blk_conjTranspose___ad3e91286297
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_77.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Key_Chi_jAut_isUnit
import Theorems.hex_b4.hex_b3.Thm_ReciprocityTheory_ChartRestriction_G_Key_Chi_sp_keyH
import Theorems.hex_5f.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Key_Chi_sub_conjTranspose_of_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ThFr.mix_self
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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
open NumberField Matrix Complex
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory.CanTh (canTh canMult translConst)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
variable (idx : Fin g ≃ X.Ψ × Fin r)
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi
variable (bas bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
variable {bas bas'} (hs : IsSympl X bas) (hs' : IsSympl X bas')
include hs hs'
variable {x : Frame X.Ψ r} (hx : x ∈ X.dom)
include hx
namespace GlobalTheory.ThFr
theorem _root_.solution (z : Fin g → ℂ) :
    (hMat X bas idx x *ᵥ z) ⬝ᵥ imInv X bas idx x *ᵥ (hMat X bas idx x *ᵥ z) =
      (hMat X bas' idx x *ᵥ z) ⬝ᵥ imInv X bas' idx x *ᵥ (hMat X bas' idx x *ᵥ z) +
        2 * I * expArg (chgSp bas bas') (tauMat X bas idx x) (hMat X bas idx x *ᵥ z) := by
  obtain ⟨hτ', hh', -⟩ := period_chgSp idx hs hs' hx
  have hγ := chgSp_mem hs hs'
  have hτs := tauMat_isSymm idx hs hx
  have hτ's := tauMat_isSymm idx hs' hx
  have hS : tauMat X bas idx x ∈ SiegelH (Fin g) := ⟨hτs, tauMat_im_posDef idx hs hx⟩
  have hJu : IsUnit (jAut (chgSp bas bas') (tauMat X bas idx x)).det := jAut_isUnit hγ hS
  have hJHu : IsUnit (jAut (chgSp bas bas') (tauMat X bas idx x))ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hJu.star
  have hI : imInv X bas idx x = (imC (tauMat X bas idx x))⁻¹ :=
    GlobalTheory.CanTh.imInv_eq_inv_map (tauMat_im_posDef idx hs hx)
  have hI' : imInv X bas' idx x = (imC (tauMat X bas' idx x))⁻¹ :=
    GlobalTheory.CanTh.imInv_eq_inv_map (tauMat_im_posDef idx hs' hx)
  have hYY : (imC (tauMat X bas idx x))⁻¹ * imC (tauMat X bas idx x) = 1 := by
    rw [← hI]
    exact GlobalTheory.CanTh.imInv_mul (tauMat_im_posDef idx hs hx)
  have hN : tauMat X bas' idx x * jAut (chgSp bas bas') (tauMat X bas idx x) =
      nAut (chgSp bas bas') (tauMat X bas idx x) := by
    rw [hτ']
    show nAut (chgSp bas bas') (tauMat X bas idx x) * (jAut (chgSp bas bas') (tauMat X bas idx x))⁻¹ *
      jAut (chgSp bas bas') (tauMat X bas idx x) = _
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJu, Matrix.mul_one]
  have e1 : (jAut (chgSp bas bas') (tauMat X bas idx x))ᴴ * ((2 * I) • imC (tauMat X bas' idx x)) *
      jAut (chgSp bas bas') (tauMat X bas idx x) = (2 * I) • imC (tauMat X bas idx x) := by
    rw [← sub_conjTranspose_of_symm hτ's, ← sub_conjTranspose_of_symm hτs, ← sp_keyH hγ (tauMat X bas idx x), ← hN,
      Matrix.conjTranspose_mul]
    noncomm_ring
  have e2 : (jAut (chgSp bas bas') (tauMat X bas idx x))ᴴ * imC (tauMat X bas' idx x) *
      jAut (chgSp bas bas') (tauMat X bas idx x) = imC (tauMat X bas idx x) := by
    rw [Matrix.mul_smul, Matrix.smul_mul] at e1
    exact smul_right_injective _ (by simp [Complex.I_ne_zero]) e1
  have hYinv : (imC (tauMat X bas' idx x))⁻¹ = jAut (chgSp bas bas') (tauMat X bas idx x) *
      (imC (tauMat X bas idx x))⁻¹ * (jAut (chgSp bas bas') (tauMat X bas idx x))ᴴ := by
    rw [← e2, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJu,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJHu, Matrix.mul_one]
  have hJH : (jAut (chgSp bas bas') (tauMat X bas idx x))ᴴ = (jAut (chgSp bas bas') (tauMat X bas idx x))ᵀ -
      (2 * I) • (imC (tauMat X bas idx x) * ((cMat (chgSp bas bas')).toBlocks₂₁)ᵀ) := by
    have ht : (tauMat X bas idx x)ᴴ = tauMat X bas idx x - (2 * I) • imC (tauMat X bas idx x) := by
      rw [← sub_conjTranspose_of_symm hτs]
      abel
    simp only [jAut]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, blk_conjTranspose₂₁, blk_conjTranspose₂₂, ht,
      Matrix.transpose_add, Matrix.transpose_mul, hτs.eq, Matrix.sub_mul, Matrix.smul_mul]
    abel
  have hJJ : (imC (tauMat X bas idx x))⁻¹ * (jAut (chgSp bas bas') (tauMat X bas idx x))ᵀ *
      ((jAut (chgSp bas bas') (tauMat X bas idx x))⁻¹)ᵀ = (imC (tauMat X bas idx x))⁻¹ := by
    rw [Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hJu, Matrix.transpose_one,
      Matrix.mul_one]
  have hM : (imC (tauMat X bas idx x))⁻¹ * (jAut (chgSp bas bas') (tauMat X bas idx x))ᴴ *
      ((jAut (chgSp bas bas') (tauMat X bas idx x))⁻¹)ᵀ = (imC (tauMat X bas idx x))⁻¹ -
      (2 * I) • (((cMat (chgSp bas bas')).toBlocks₂₁)ᵀ * ((jAut (chgSp bas bas') (tauMat X bas idx x))⁻¹)ᵀ) := by
    rw [hJH]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hYY,
      Matrix.one_mul, hJJ]
  have hq : ∀ ζ : Fin g → ℂ, (((jAut (chgSp bas bas') (tauMat X bas idx x))⁻¹)ᵀ *ᵥ ζ) ⬝ᵥ
      (jAut (chgSp bas bas') (tauMat X bas idx x) * (imC (tauMat X bas idx x))⁻¹ *
        (jAut (chgSp bas bas') (tauMat X bas idx x))ᴴ) *ᵥ
        (((jAut (chgSp bas bas') (tauMat X bas idx x))⁻¹)ᵀ *ᵥ ζ) =
      ζ ⬝ᵥ ((imC (tauMat X bas idx x))⁻¹ * (jAut (chgSp bas bas') (tauMat X bas idx x))ᴴ *
        ((jAut (chgSp bas bas') (tauMat X bas idx x))⁻¹)ᵀ) *ᵥ ζ := by
    intro ζ
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    congr 2
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hJu]
  have hE : ∀ ζ : Fin g → ℂ, ζ ⬝ᵥ (((cMat (chgSp bas bas')).toBlocks₂₁)ᵀ *
      ((jAut (chgSp bas bas') (tauMat X bas idx x))⁻¹)ᵀ) *ᵥ ζ =
      expArg (chgSp bas bas') (tauMat X bas idx x) ζ := by
    intro ζ
    rw [← Matrix.transpose_mul, Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
    rfl
  have hsm : ∀ (c : ℂ) (M : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℂ), (c • M) *ᵥ v = c • (M *ᵥ v) :=
    fun c M v => by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hI, hI', hh', ← Matrix.mulVec_mulVec, hYinv, hq, hM]
  simp only [Matrix.sub_mulVec, hsm, dotProduct_sub, dotProduct_smul, smul_eq_mul, hE]
  ring
end GlobalTheory.ThFr
