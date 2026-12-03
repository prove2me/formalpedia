-- Prove2me | solution 1 for GlobalTheory.SW.KernSym.kZero_ortho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:00:36.544307+00:00
-- url     : https://prove2.me/submissions/5556f6fe-207c-4c0e-ae1d-c230da59edae

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Theorems.hex_84.hex_77.Thm_GlobalTheory_SW_KernSym_det_cj
import Theorems.hex_3d.hex_d4.Thm_GlobalTheory_SW_KernSym_expM_ortho
import Theorems.hex_dc.hex_16.Thm_GlobalTheory_SW_KernSym_aLin_eq
import Theorems.hex_f3.hex_69.Thm_GlobalTheory_SW_KernSym_aAnti_eq
import Theorems.hex_2f.hex_cf.Thm_GlobalTheory_SW_KernSym_gram_eq_mul
import Theorems.hex_d4.hex_31.Thm_GlobalTheory_SW_KernSym_kZero_eq
import Theorems.hex_46.hex_75.Thm_GlobalTheory_SW_KernSym_sgnM_mul_self
import Theorems.hex_b1.hex_e5.Thm_GlobalTheory_SW_DblPoint_re_kappa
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)
variable {X}
namespace GlobalTheory.SW.KernSym
theorem _root_.solution {x : Frame X.Ψ r} (hx : ∀ τ : X.Ψ, gram τ.1 X.Gm (mat x τ) = sgnM X)
    (z w : Fin n → Fin g → ℂ) :
    kZero X idx x x z w = ((∏ τ : X.Ψ, normSq (mat x τ).det ^ (n / 2) : ℝ) : ℂ) *
      cexp (∑ τ : X.Ψ, ∑ a, ∑ k, ((π * -(τ.1 X.κ0).im : ℝ) : ℂ) * z k (idx.symm (τ, a)) *
        w k (idx.symm (τ, a))) := by
  rw [kZero_eq, Complex.exp_sum, ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have h := hx τ
  rw [gram_eq_mul] at h
  have hd := congrArg det h
  have hd' := congrArg det (sgnM_mul_self X)
  rw [det_mul, det_mul, det_transpose] at hd
  rw [det_mul, det_one] at hd'
  have h0 := left_ne_zero_of_mul_eq_one hd'
  rw [← hd] at h0
  have h1 : IsUnit (mat x τ).det :=
    isUnit_iff_ne_zero.2 (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
  have h2 : IsUnit (cj (mat x τ)).det := isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h0)
  have hSt : (sgnM X)ᵀ = sgnM X := by rw [sgnM, diagonal_transpose]
  have hmix (M : Matrix (Fin r) (Fin r) ℂ) : mix X.p0 (sgnM X * M) M = M := by
    ext a c
    simp only [mix, of_apply, sgnM, diagonal_mul, sgn]
    split_ifs <;> simp
  have hA : aLin X x x τ = (mat x τ)⁻¹ := by
    refine (aLin_eq X x x τ).trans ((congrArg (mix X.p0 · _) ?_).trans (hmix _))
    rw [← hSt, ← h, transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right _ _ h1]
  have hB : aAnti X x x τ = (cj (mat x τ))⁻¹ := by
    refine (aAnti_eq X x x τ).trans ((congrArg (mix X.p0 · _) ?_).trans (hmix _))
    rw [← h, mul_nonsing_inv_cancel_right _ _ h2]
  have hκ : τ.1 X.κ0 = -(I * (-(τ.1 X.κ0).im : ℝ)) :=
    Complex.ext (by simp [DblPoint.re_kappa]) (by simp)
  have hM : kM X x x τ = ((-(τ.1 X.κ0).im : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [kM, hA, hB, ← expM_ortho (neg_pos.2 (X.κ0_sign τ)).ne' (sgnM_mul_self X) hSt h, ← hκ]
  rw [hM, hA, hB, det_nonsing_inv, det_nonsing_inv, Ring.inverse_eq_inv', ← mul_inv, inv_pow,
    inv_inv, det_cj, mul_conj, ofReal_pow, Finset.sum_comm, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mulVec, one_mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mixV, Pi.smul_apply, smul_eq_mul, ofReal_mul]
  split_ifs <;> ring
end GlobalTheory.SW.KernSym
