-- Prove2me | solution 1 for GlobalTheory.Dict.VacNorm.norm_factor_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:06:44.065618+00:00
-- url     : https://prove2.me/submissions/269b412c-bb2c-4f15-907b-b5019fdf094a

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_75.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuumStatement
import Definitions.hex_37.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetHermitianFormAtFramePeriodCoordsOfUnitFrameStatement
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Theorems.hex_f0.hex_8e.Thm_GlobalTheory_Dict_VacNorm_exists_sympl_of_selfD
import Theorems.hex_92.hex_a4.Thm_GlobalTheory_Dict_VacNorm_norm_sq_of_mean
import Theorems.hex_4e.hex_41.Thm_GlobalTheory_Dict_VacNorm_exists_factor
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_e7.hex_09.Thm_GlobalTheory_T_det_hermitianFormAtFramePeriodCoords_of_unitFrame
import Theorems.hex_ab.hex_42.Thm_GlobalTheory_T_periodCoordinateTheta_of_signedHeisenbergVacuum
import Theorems.hex_2e.hex_fd.Thm_GlobalTheory_ThFr_per_sum
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_ThFr_per_zsmul
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacNorm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
namespace GlobalTheory.Dict.VacNorm
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ w : E, IsIntegral ℤ w → w + cc w = 1 → ∀ L : Lt E r, SelfD X L → ∀ v : TF n g, IsVac X bas w (tens (stdL E n) L) v → ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ X.dom, IsUnitFr X x → ∀ (θ : (Fin g → ℂ) → ℂ) (κ : ℂ), IsTheta1 X bas idx w x L θ → MeanOne X bas idx x L θ → (∀ z : Fin n → Fin g → ℂ, ∏ b, θ (z b) = κ * thA X bas idx v x z) → ‖κ‖ = ρ := by
  intro E _ _ _ r X g bas idx n hs hn w hw hw' L hL v hv
  obtain ⟨b, hb, hb'⟩ := exists_sympl_of_selfD hs hL
  obtain ⟨c₁, c₂, C, hC, h₁, h₂, hx'⟩ := GlobalTheory.T.periodCoordinateTheta_of_signedHeisenbergVacuum E r X g bas idx n hs hn w hw hw' L hL v hv b hb hb'
  have hc : ∀ τ : X.Ψ, 0 < X.c τ := fun τ => by
    have h : τ.1 X.ξ0 ≠ 0 := (map_ne_zero_iff τ.1 τ.1.injective).2 X.ξ0_ne
    unfold Data.c
    positivity
  have hD : 0 < ∏ τ : X.Ψ, X.c τ ^ r := Finset.prod_pos fun τ _ => pow_pos (hc τ) _
  have hC' : 0 < ‖C‖ := norm_pos_iff.2 hC
  refine ⟨Real.sqrt (2 ^ g / ∏ τ : X.Ψ, X.c τ ^ r) ^ (n / 2) / ‖C‖, by positivity, ?_⟩
  intro x hx hu θ κ hθ ⟨A, Fd, hA, hFd, hm⟩ hκ
  obtain ⟨hh, hτ, hH, -, hth⟩ := hx' x hx _ _ rfl rfl
  clear hx'
  set P : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i k => pv X idx x (b (Sum.inl k)) i with hP
  set Q : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i k => pv X idx x (b (Sum.inr k)) i with hQ
  have hPu : IsUnit P.det := by
    by_contra hne
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp at hne
    · haveI : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
      rw [nonsing_inv_apply_not_isUnit _ hne, det_zero] at hh
      exact not_isUnit_zero hh
  generalize hh' : P⁻¹ = h at *
  generalize hτ' : h * Q = τ at *
  have hhP : h * P = 1 := by rw [← hh', nonsing_inv_mul _ hPu]
  have hK : ∀ z : Fin n → Fin g → ℂ, ∏ k, θ (z k) = (κ * C * h.det ^ (n / 2)) *
      ∏ k, (fun z => cexp (Real.pi / 2 * ((h *ᵥ z) ⬝ᵥ ((τ.map Complex.im)⁻¹.map fun t : ℝ => (t : ℂ)) *ᵥ
        (h *ᵥ z))) * thetaChar τ c₁ c₂ (h *ᵥ z)) (z k) := fun z => by
    rw [hκ, hth]; ring
  rw [eq_div_iff hC'.ne']
  rcases eq_or_ne n 0 with rfl | hn0
  · have := congrArg norm (hK fun i => i.elim0)
    simpa using this.symm
  have hθ0 : ∃ z₀, θ z₀ ≠ 0 := by
    by_contra! h0
    simp [h0] at hm
  obtain ⟨z₀, hz₀⟩ := hθ0
  obtain ⟨a, ha, haK⟩ := exists_factor (θ₀ := fun z => cexp (Real.pi / 2 * ((h *ᵥ z) ⬝ᵥ
    ((τ.map Complex.im)⁻¹.map fun t : ℝ => (t : ℂ)) *ᵥ (h *ᵥ z))) * thetaChar τ c₁ c₂ (h *ᵥ z)) hn0 hz₀ hK
  have hpv : ∀ m : Fin g ⊕ Fin g → ℤ, h *ᵥ pv X idx x (∑ j, m j • b j) =
      (fun i => (m (Sum.inl i) : ℂ)) + τ *ᵥ (fun i => (m (Sum.inr i) : ℂ)) := by
    intro m
    have : pv X idx x (∑ j, m j • b j) =
        P *ᵥ (fun i => (m (Sum.inl i) : ℂ)) + Q *ᵥ (fun i => (m (Sum.inr i) : ℂ)) := by
      funext i
      rw [pv, per_sum]
      simp only [per_zsmul, Fintype.sum_sum_type, hP, hQ, pv]
      simp [mulVec, dotProduct, mul_comm]
    rw [this, mulVec_add, mulVec_mulVec, mulVec_mulVec, hhP, hτ', one_mulVec]
  have hA' : ∀ lam, lam ∈ A ↔ ∃ m n : Fin g → ℤ,
      h *ᵥ lam = (fun i => (m i : ℂ)) + τ *ᵥ (fun i => (n i : ℂ)) := by
    intro lam
    rw [hA]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, rfl⟩ := (hb u).1 hu
      exact ⟨_, _, hpv m⟩
    · rintro ⟨m, m', e⟩
      refine ⟨_, (hb _).2 ⟨Sum.elim m m', rfl⟩, ?_⟩
      have e' : h *ᵥ lam = h *ᵥ pv X idx x (∑ j, Sum.elim m m' j • b j) := e.trans (hpv (Sum.elim m m')).symm
      have := congrArg (h⁻¹ *ᵥ ·) e'
      simpa only [mulVec_mulVec, nonsing_inv_mul _ hh, one_mulVec] using this
  have hsq := norm_sq_of_mean hτ hh h₁ h₂ hA' hH ha (fun p hp => by
    obtain ⟨u, hu, rfl⟩ := (hA p).1 hp
    refine ⟨eps1 X w u, ?_, fun z => congrFun (hθ.2 u hu) z⟩
    rw [eps1, Complex.norm_exp]
    simp) hFd hm
  have hY := hτ.2.det_pos
  have hdet := GlobalTheory.T.det_hermitianFormAtFramePeriodCoords_of_unitFrame E r X g bas idx n hs hn x hx hu
    (hᵀ * ((τ.map Complex.im)⁻¹.map fun t : ℝ => (t : ℂ)) * h.map (starRingEnd ℂ)) (fun z w' => by
      have : star (h *ᵥ w') = h.map (starRingEnd ℂ) *ᵥ star w' := by
        funext i; simp [mulVec, dotProduct]
      rw [hH, hermForm, this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose])
  have e1 : (h.map (starRingEnd ℂ)).det = conj h.det := ((starRingEnd ℂ).map_det h).symm
  have e2 : ((τ.map Complex.im)⁻¹.map fun t : ℝ => (t : ℂ)).det = (((τ.map Complex.im).det⁻¹ : ℝ) : ℂ) := by
    rw [← Ring.inverse_eq_inv, ← det_nonsing_inv]
    exact (Complex.ofRealHom.map_det _).symm
  rw [det_mul, det_mul, det_transpose, e1, e2, mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hdet
  have hdet' : ‖h.det‖ ^ 2 * (τ.map Complex.im).det⁻¹ = ∏ τ : X.Ψ, X.c τ ^ r := by exact_mod_cast hdet
  have hh0 : 0 < ‖h.det‖ := norm_pos_iff.2 hh.ne_zero
  have e3 : ‖a‖ ^ 2 = Real.sqrt (2 ^ g / ∏ τ : X.Ψ, X.c τ ^ r) * ‖h.det‖ := by
    rw [hsq, ← Real.sqrt_sq hh0.le, ← Real.sqrt_mul (by positivity), ← hdet']
    congr 1
    field_simp
  have e4 := congrArg norm haK
  obtain ⟨k, rfl⟩ := hn.two_dvd
  rw [Nat.mul_div_cancel_left _ two_pos] at e4 ⊢
  rw [norm_pow, pow_mul, e3, mul_pow, norm_mul, norm_mul, norm_pow] at e4
  exact (mul_right_cancel₀ (pow_ne_zero _ hh0.ne') e4).symm
end GlobalTheory.Dict.VacNorm
