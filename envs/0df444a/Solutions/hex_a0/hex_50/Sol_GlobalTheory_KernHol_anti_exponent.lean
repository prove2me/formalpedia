-- Prove2me | solution 1 for GlobalTheory.KernHol.anti_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:11:58.222257+00:00
-- url     : https://prove2.me/submissions/55dfeae6-608d-435e-8090-bd79faac1249

import Mathlib
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
import Theorems.hex_b9.hex_9d.Thm_GlobalTheory_KernHol_anti_inv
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
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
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
variable {r : ℕ}
namespace GlobalTheory.KernHol
theorem _root_.solution (G L A S : Matrix (Fin r) (Fin r) ℂ) (a : ℂ) (hG : IsUnit G.det)
    (hH : Gᴴ = G) (hL : IsUnit L.det) (hS : Sᵀ = S) (hSS : S * S = 1)
    (hc : S * (L⁻¹ᵀ * G * A⁻¹) = (L⁻¹ᵀ * G * A⁻¹) * S) (ha : conj a = -a)
    (hY : IsUnit (imH (a • ((L⁻¹ * S * L)ᵀ * G))).det) :
    ((2 * I)⁻¹ * a) • (S * (L⁻¹ᵀ * G * (imH (a • ((L⁻¹ * S * L)ᵀ * G)))⁻¹ * G * A⁻¹) +
      (L⁻¹ᵀ * G * (imH (a • ((L⁻¹ * S * L)ᵀ * G)))⁻¹ * G * A⁻¹) * S) = L⁻¹ᵀ * G * A⁻¹ := by
  have hLt : IsUnit Lᵀ.det := by rwa [det_transpose]
  set W := (L⁻¹ * S * L)ᵀ * G with hW
  have hW' : W = Lᵀ * S * Lᵀ⁻¹ * G := by
    rw [hW, transpose_mul, transpose_mul, hS, transpose_nonsing_inv, ← Matrix.mul_assoc]
  clear_value W
  rw [transpose_nonsing_inv] at hc ⊢
  have w1 : W * G⁻¹ * W = G := by
    rw [hW']
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv_cancel_left _ _ hG, nonsing_inv_mul_cancel_left _ _ hLt,
      ← Matrix.mul_assoc S, hSS, Matrix.one_mul, mul_nonsing_inv_cancel_left _ _ hLt]
  have w2 : Wᴴ * G⁻¹ * Wᴴ = G := by
    have := congrArg conjTranspose w1
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv, hH,
      ← Matrix.mul_assoc] at this
  have hy : imH (a • W) = ((2 * I)⁻¹ * a) • W + ((2 * I)⁻¹ * a) • Wᴴ := by
    rw [imH, conjTranspose_smul, RCLike.star_def, ha, neg_smul, sub_neg_eq_add, smul_add, smul_smul,
      smul_smul]
  rw [hy] at hY ⊢
  have k := anti_inv G _ _ hG (by simp only [Matrix.smul_mul, Matrix.mul_smul, w1, w2]) hY
  generalize (((2 * I)⁻¹ * a) • W + ((2 * I)⁻¹ * a) • Wᴴ)⁻¹ = V at k ⊢
  have s1 : S * (Lᵀ⁻¹ * G) = Lᵀ⁻¹ * W := by
    rw [hW']
    simp only [Matrix.mul_assoc]
    rw [nonsing_inv_mul_cancel_left _ _ hLt]
  have s2 : G * A⁻¹ * S = W * A⁻¹ := by
    rw [hW']
    simp only [Matrix.mul_assoc] at hc ⊢
    rw [hc, mul_nonsing_inv_cancel_left _ _ hLt]
  conv_rhs => rw [← k]
  calc _ = ((2 * I)⁻¹ * a) • (S * (Lᵀ⁻¹ * G) * V * G * A⁻¹ + Lᵀ⁻¹ * G * V * (G * A⁻¹ * S)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [s1, s2]
        simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
          Matrix.mul_smul, smul_add]
end GlobalTheory.KernHol
