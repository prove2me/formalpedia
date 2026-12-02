-- Prove2me | solution 1 for GlobalTheory.KernHol.kRed_rmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:14:32.02917+00:00
-- url     : https://prove2.me/submissions/1dad7556-9785-4abc-a65b-8ff802e0b69c

import Mathlib
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
import Theorems.hex_06.hex_c4.Thm_GlobalTheory_KernHol_upMat_mulVec
import Theorems.hex_80.hex_02.Thm_GlobalTheory_KernHol_lowMat_mulVec
import Theorems.hex_3b.hex_eb.Thm_GlobalTheory_KernHol_aAnti_rmul
import Theorems.hex_05.hex_14.Thm_GlobalTheory_KernHol_aLin_rmul
import Theorems.hex_f1.hex_e7.Thm_GlobalTheory_KernHol_det_moves
import Theorems.hex_87.hex_26.Thm_GlobalTheory_KernHol_borMat_mulVec
import Theorems.hex_7b.hex_78.Thm_GlobalTheory_PerMove_bor_diag_ne
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.KernHol
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)
variable {X} {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) (τ : X.Ψ)
include hb
omit τ
namespace GlobalTheory.KernHol
theorem _root_.solution (x₁ x₂ : Frame X.Ψ r) (z w : Fin n → Fin g → ℂ) :
    kRed X idx (rmul x₁ b) x₂ (fun k => (borMat X b).submatrix idx idx *ᵥ z k) w =
      (∏ p, (rowFac X (fun τ a => b τ a a) p)⁻¹) ^ (n / 2) * kRed X idx x₁ x₂ z w := by
  rw [kRed, kRed, Fintype.prod_prod_type, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have hd := det_moves hb τ
  have h0 : (lowMat X b τ).det * (upMat X b τ).det ≠ 0 := by
    rw [hd]
    exact Finset.prod_ne_zero_iff.2 fun a _ =>
      rowFac_ne_zero (fun τ a => PerMove.bor_diag_ne hb τ a) _
  have e1 (w k) : mix X idx (fun k => (borMat X b).submatrix idx idx *ᵥ z k) w τ k =
      upMat X b τ *ᵥ mix X idx z w τ k := by
    refine Eq.trans ?_ (upMat_mulVec hb τ _ _).symm
    funext a
    simp only [mix]
    split_ifs with h
    · simp only [borMat_mulVec, borMat_of_lt X b τ h]
    · rfl
  have e2 (w k) : mix X idx w (fun k => (borMat X b).submatrix idx idx *ᵥ z k) τ k =
      lowMat X b τ *ᵥ mix X idx w z τ k := by
    refine Eq.trans ?_ (lowMat_mulVec hb τ _ _).symm
    funext a
    simp only [mix]
    split_ifs with h
    · rfl
    · simp only [borMat_mulVec, borMat_of_le X b τ (not_lt.1 h)]
  have i1 (M : Matrix (Fin r) (Fin r) ℂ) (v) : (upMat X b τ * M)⁻¹ *ᵥ upMat X b τ *ᵥ v = M⁻¹ *ᵥ v := by
    rw [mulVec_mulVec, Matrix.mul_inv_rev,
      nonsing_inv_mul_cancel_right _ _ (right_ne_zero_of_mul h0).isUnit]
  have i2 (M : Matrix (Fin r) (Fin r) ℂ) (v) :
      (lowMat X b τ * M)⁻¹ *ᵥ lowMat X b τ *ᵥ v = M⁻¹ *ᵥ v := by
    rw [mulVec_mulVec, Matrix.mul_inv_rev,
      nonsing_inv_mul_cancel_right _ _ (left_ne_zero_of_mul h0).isUnit]
  simp only [e1, e2, aLin_rmul hb, aAnti_rmul hb, i1, i2]
  rw [Finset.prod_inv_distrib, ← hd, det_mul, det_mul, mul_mul_mul_comm, mul_pow, mul_inv, inv_pow,
    mul_assoc]
end GlobalTheory.KernHol
