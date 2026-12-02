-- Prove2me | solution 1 for GlobalTheory.KernHol.kZero_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:19:12.049673+00:00
-- url     : https://prove2.me/submissions/0aa15649-3c2b-4ae5-9861-fa60ea64d4b3

import Mathlib
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
import Theorems.hex_35.hex_9b.Thm_GlobalTheory_KernHol_split_form
import Theorems.hex_62.hex_0f.Thm_GlobalTheory_KernHol_anti_frames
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
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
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
namespace GlobalTheory.KernHol
theorem _root_.solution {x₁ x₂ : Frame X.Ψ r} (h₁ : x₁ ∈ X.dom) (h₂ : x₂ ∈ X.dom) :
    ∃ γ γ' : X.Ψ → Fin q0 → Fin X.p0 → ℂ, ∀ z w : Fin n → Fin g → ℂ, kZero X idx x₁ x₂ z w =
      cexp (bal X hr idx γ w) * (cexp (bal X hr idx γ' z) * kRed X idx x₁ x₂ z w) := by
  let N : X.Ψ → Matrix (Fin r) (Fin r) ℂ := fun τ => (aLin X x₁ x₂ τ)⁻¹ᵀ * X.Gm.map τ.1 *
    (imH (dblZ X x₁ x₂ τ))⁻¹ * X.Gm.map τ.1 * (aAnti X x₁ x₂ τ)⁻¹
  let s : X.Ψ → ℂ := fun τ => Real.pi * -(τ.1 X.κ0 ^ 2 / 4)
  refine ⟨fun τ i j => s τ * N τ (rowIdx hr (.inr j)) (rowIdx hr (.inl i)),
    fun τ i j => s τ * N τ (rowIdx hr (.inl i)) (rowIdx hr (.inr j)), fun z w => ?_⟩
  rw [kZero, kRed, bal, bal, Complex.exp_sum, Complex.exp_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have key (D a b c d : ℂ) (h : a = b + (c + d)) :
      D * cexp a = cexp b * (cexp c * (D * cexp d)) := by
    rw [h, Complex.exp_add, Complex.exp_add]; ring
  refine key _ _ _ _ _ ?_
  have h1 (i : Fin q0) : ¬ (rowIdx hr (.inl i) : ℕ) < X.p0 := by simp
  have h2 (j : Fin X.p0) : (rowIdx hr (.inr j) : ℕ) < X.p0 := by
    have := j.isLt; rw [rowIdx_inr]; omega
  have c3 (f : Fin q0 → Fin X.p0 → Fin n → ℂ) :
      ∑ a, ∑ b, ∑ k, f a b k = ∑ k, ∑ a, ∑ b, f a b k := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [c3, c3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := split_form hr (N τ) _ _ (anti_frames X h₁ h₂ τ) (mix X idx z w τ k) (mix X idx w z τ k)
  have e1 : (fun a : Fin r => if (a : ℕ) < X.p0 then mix X idx z w τ k a else -mix X idx z w τ k a) =
      mix X idx z (-w) τ k := by
    funext a
    by_cases h : (a : ℕ) < X.p0 <;> simp [mix, h]
  have e2 : dblz' X idx x₁ x₂ z w τ k ⬝ᵥ (imH (dblZ X x₁ x₂ τ))⁻¹ *ᵥ dblz X idx x₁ x₂ z w τ k =
      -(τ.1 X.κ0 ^ 2 / 4) * (mix X idx w z τ k ⬝ᵥ N τ *ᵥ mix X idx z w τ k) := by
    change ((τ.1 X.κ0 / 2) • (((aLin X x₁ x₂ τ)⁻¹ *ᵥ mix X idx w z τ k) ᵥ* X.Gm.map τ.1)) ⬝ᵥ
      _ *ᵥ ((-(τ.1 X.κ0 / 2)) • (X.Gm.map τ.1 *ᵥ (aAnti X x₁ x₂ τ)⁻¹ *ᵥ mix X idx z w τ k)) = _
    simp only [N, ← mulVec_mulVec]
    rw [smul_dotProduct, mulVec_smul, dotProduct_smul, ← dotProduct_mulVec,
      dotProduct_mulVec (mix X idx w z τ k), vecMul_transpose]
    simp only [smul_eq_mul]
    ring
  rw [e1, ← mulVec_mulVec (mix X idx z (-w) τ k), ← mulVec_mulVec _ (aLin X x₁ x₂ τ)⁻¹ᵀ,
    dotProduct_mulVec _ (aLin X x₁ x₂ τ)⁻¹ᵀ,
    vecMul_transpose] at h
  have m1 (z w : Fin n → Fin g → ℂ) (i) : mix X idx z w τ k (rowIdx hr (.inl i)) =
    w k (idx.symm (τ, rowIdx hr (.inl i))) := if_neg (h1 i)
  have m2 (z w : Fin n → Fin g → ℂ) (i) : mix X idx z w τ k (rowIdx hr (.inr i)) =
    z k (idx.symm (τ, rowIdx hr (.inr i))) := if_pos (h2 i)
  simp only [m1, m2] at h
  simp only [mul_assoc (s τ), ← Finset.mul_sum]
  rw [e2]
  simp only [s]
  have hI : (2 * I)⁻¹ = -I / 2 := by rw [mul_inv, inv_I]; ring
  rw [hI] at h
  have fin (F R S S' κ : ℂ) (h : -I / 2 * (κ / 4) * F =
      -(1 / 2) * R + -I / 2 * (κ / 4) * S + -I / 2 * (κ / 4) * S') : π * (-(κ ^ 2 / 4) * F) =
      π * -(κ ^ 2 / 4) * S' + (π * -(κ ^ 2 / 4) * S + π * (I * κ) * R) := by
    linear_combination (π * (-2 * I * κ)) * h - (π * κ ^ 2 / 4 * (F - S - S')) * I_mul_I
  exact fin _ _ _ _ _ h
end GlobalTheory.KernHol
