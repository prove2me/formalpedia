-- Prove2me | solution 1 for GlobalTheory.KernHol.anti_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:14:31.190258+00:00
-- url     : https://prove2.me/submissions/58c5e724-9eab-4ded-b4dc-4405a1d66b34

import Mathlib
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
import Theorems.hex_9f.hex_cf.Thm_GlobalTheory_KernHol_sign_comm
import Theorems.hex_a0.hex_50.Thm_GlobalTheory_KernHol_anti_exponent
import Theorems.hex_59.hex_8a.Thm_GlobalTheory_PerMove_map_cc
import Theorems.hex_78.hex_bf.Thm_GlobalTheory_SW_Base_map_cc
import Theorems.hex_e8.hex_04.Thm_GlobalTheory_SW_dblZ_mem_Hn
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
namespace GlobalTheory.KernHol
theorem _root_.solution {x₁ x₂ : Frame X.Ψ r} (h₁ : x₁ ∈ X.dom) (h₂ : x₂ ∈ X.dom) (τ : X.Ψ) :
    ((2 * I)⁻¹ * (τ.1 X.κ0 / 4)) • (diagonal (fun a : Fin r => (-(sgn X.p0 a : ℝ) : ℂ)) *
      ((aLin X x₁ x₂ τ)⁻¹ᵀ * X.Gm.map τ.1 * (imH (dblZ X x₁ x₂ τ))⁻¹ * X.Gm.map τ.1 *
        (aAnti X x₁ x₂ τ)⁻¹) +
      ((aLin X x₁ x₂ τ)⁻¹ᵀ * X.Gm.map τ.1 * (imH (dblZ X x₁ x₂ τ))⁻¹ * X.Gm.map τ.1 *
        (aAnti X x₁ x₂ τ)⁻¹) * diagonal (fun a : Fin r => (-(sgn X.p0 a : ℝ) : ℂ))) =
      (aLin X x₁ x₂ τ)⁻¹ᵀ * X.Gm.map τ.1 * (aAnti X x₁ x₂ τ)⁻¹ := by
  obtain ⟨-, hZ, hd⟩ := GlobalTheory.SW.dblZ_mem_Hn E r X x₁ h₁ x₂ h₂
  obtain ⟨hL, hA, -⟩ := hd τ
  let P : Matrix (Fin r) (Fin r) ℂ := diagonal fun a => if (a : ℕ) < X.p0 then 1 else 0
  let Q : Matrix (Fin r) (Fin r) ℂ := diagonal fun a => if (a : ℕ) < X.p0 then 0 else 1
  have hS : diagonal (fun a : Fin r => (-(sgn X.p0 a : ℝ) : ℂ)) = Q - P := by
    rw [diagonal_sub]
    congr 1
    funext a
    by_cases h : (a : ℕ) < X.p0 <;> simp [sgn, h]
  have hy : (mat x₂ τ).map conj * ((mat x₂ τ)⁻¹).map conj = 1 := by
    rw [← Matrix.map_mul, mul_nonsing_inv _ (h₂ τ).1.isUnit]; simp
  refine anti_exponent _ _ _ _ _ ?_ ?_ hL.isUnit (diagonal_transpose _) ?_ ?_ ?_
    (hZ τ).det_pos.ne'.isUnit
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((map_ne_zero τ.1).2 X.Gm_det).isUnit
  · ext a b
    rw [conjTranspose_apply, map_apply, map_apply, RCLike.star_def, ← PerMove.map_cc, X.Gm_herm]
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    by_cases h : (a : ℕ) < X.p0 <;> simp [sgn, h]
  · rw [hS]
    refine sign_comm _ _ (mat x₁ τ) ((mat x₂ τ).map conj) _ P Q hL.isUnit hA.isUnit
      (h₁ τ).1.isUnit (isUnit_det_of_right_inverse hy) ?_ ?_ ?_ (diagonal_transpose _)
      (diagonal_transpose _) ?_ ?_ ?_ ?_
    · rw [diagonal_add, ← diagonal_one]
      congr 1
      funext a
      split_ifs <;> simp
    · rw [diagonal_mul_diagonal, ← diagonal_zero]
      congr 1
      funext a
      split_ifs <;> simp
    · rw [diagonal_mul_diagonal, ← diagonal_zero]
      congr 1
      funext a
      split_ifs <;> simp
    · ext a c
      simp only [Q, diagonal_mul, aLin, of_apply]
      split_ifs <;> simp
    · ext a c
      simp only [P, diagonal_mul, aAnti, of_apply]
      split_ifs <;> simp [mul_apply, mat]
    · rw [inv_eq_right_inv hy]
      ext a c
      simp only [Q, diagonal_mul, aAnti, of_apply]
      split_ifs <;> simp
    · ext a c
      simp only [P, diagonal_mul, aLin, of_apply]
      split_ifs <;> simp [mul_apply, mat, mul_comm]
  · have h := emb_neg_half X τ
    rw [map_neg, map_div₀, map_ofNat] at h
    have h' : τ.1 X.κ0 / 4 = -(I * (X.c τ / 4 : ℝ)) := by
      push_cast at h ⊢
      linear_combination (-1 / 2) * h
    rw [h', map_neg, map_mul, conj_I, conj_ofReal]
    ring
end GlobalTheory.KernHol
