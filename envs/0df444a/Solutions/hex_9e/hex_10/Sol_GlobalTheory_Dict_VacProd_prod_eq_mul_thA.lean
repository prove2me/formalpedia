-- Prove2me | solution 1 for GlobalTheory.Dict.VacProd.prod_eq_mul_thA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:06:40.143944+00:00
-- url     : https://prove2.me/submissions/3b05ba53-9d31-45ea-89c3-00dd9bc65053

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Definitions.hex_75.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuumStatement
import Definitions.hex_17.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelOneThetaEqSmulOfSelfDualLatticeStatement
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProdLevelOneThetaEqVacuumTheta
import Theorems.hex_5c.hex_0c.Thm_GlobalTheory_Dict_VacProd_thetaSign_mul_canonicalTheta_multiplier
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_f1.hex_5a.Thm_GlobalTheory_CanTh_canTh_add_period
import Theorems.hex_02.hex_21.Thm_GlobalTheory_CanTh_canTh_ne_zero
import Theorems.hex_a5.hex_ed.Thm_GlobalTheory_CanTh_differentiable_canTh
import Theorems.hex_f0.hex_8e.Thm_GlobalTheory_Dict_VacNorm_exists_sympl_of_selfD
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_58.hex_2b.Thm_GlobalTheory_T_levelOne_theta_eq_smul_of_selfDual_lattice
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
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
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacProd
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
namespace GlobalTheory.Dict.VacProd
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ w : E, IsIntegral ℤ w → w + cc w = 1 → ∀ L : Lt E r, SelfD X L → ∀ v : TF n g, IsVac X bas w (tens (stdL E n) L) v → ∀ x ∈ X.dom, ∀ θ : (Fin g → ℂ) → ℂ, IsTheta1 X bas idx w x L θ → ∃ κ : ℂ, ∀ z : Fin n → Fin g → ℂ, ∏ b, θ (z b) = κ * thA X bas idx v x z := by
  intro E _ _ _ r X g bas idx n hs hn w hw hw1 L hL v hv x hxd θ hθ
  obtain ⟨b, hbL, hb⟩ := GlobalTheory.Dict.VacNorm.exists_sympl_of_selfD hs hL
  obtain ⟨c₁, c₂, C, hC, hc₁, hc₂, H⟩ :=
    GlobalTheory.T.periodCoordinateTheta_of_signedHeisenbergVacuum E r X g bas idx n hs hn w hw hw1 L hL v hv b hbL hb
  obtain ⟨hdet, hτ, hhx, heps, hthA⟩ := H x hxd _ _ rfl rfl
  clear H
  set M₁ : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i k => pv X idx x (b (Sum.inl k)) i with hM₁
  set M₂ : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i k => pv X idx x (b (Sum.inr k)) i with hM₂
  set h : Matrix (Fin g) (Fin g) ℂ := M₁⁻¹ with hh
  set τ : Matrix (Fin g) (Fin g) ℂ := h * M₂ with hτdef
  have hτ' : τ.IsSymm ∧ (τ.map Complex.im).PosDef := hτ
  have hM₁u : IsUnit M₁.det := (Matrix.isUnit_nonsing_inv_det_iff).1 hdet

  obtain ⟨a₁, ha₁, h₁⟩ : ∃ a : Fin g → ℝ, (fun i => (a i : ℂ)) = c₁ ∧
      ∀ k, (a k : ℂ) = 0 ∨ (a k : ℂ) = 1 / 2 := by
    refine ⟨fun k => if c₁ k = 0 then 0 else 1 / 2, ?_, ?_⟩
    · funext k; rcases hc₁ k with hk | hk <;> simp [hk]
    · intro k; rcases hc₁ k with hk | hk <;> simp [hk]
  obtain ⟨a₂, ha₂⟩ : ∃ a : Fin g → ℝ, (fun i => (a i : ℂ)) = c₂ := by
    refine ⟨fun k => if c₂ k = 0 then 0 else 1 / 2, ?_⟩
    funext k; rcases hc₂ k with hk | hk <;> simp [hk]
  subst ha₁ ha₂

  have hl : ∀ m : Fin g ⊕ Fin g → ℤ, h *ᵥ pv X idx x (∑ j, m j • b j) =
      (fun i => (m (Sum.inl i) : ℂ)) + τ *ᵥ fun i => (m (Sum.inr i) : ℂ) := by
    intro m
    have hpv : pv X idx x (∑ j, m j • b j) =
        M₁ *ᵥ (fun i => (m (Sum.inl i) : ℂ)) + M₂ *ᵥ (fun i => (m (Sum.inr i) : ℂ)) := by
      funext i
      simp only [pv, Function.comp_apply, GlobalTheory.ThFr.per_sum, GlobalTheory.ThFr.per_zsmul]
      simp only [Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type, Pi.add_apply,
        Matrix.mulVec, dotProduct, hM₁, hM₂, Matrix.of_apply, pv, Function.comp_apply]
      simp only [zsmul_eq_mul]
      congr 1 <;> exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hpv, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hh,
      Matrix.nonsing_inv_mul _ hM₁u, Matrix.one_mulVec]
  have hbL' : ∀ m : Fin g ⊕ Fin g → ℤ, ∑ j, m j • b j ∈ L := fun m => (hbL _).2 ⟨m, rfl⟩

  set F : (Fin g → ℂ) → ℂ := fun z => GlobalTheory.CanTh.canTh τ a₁ a₂ (h *ᵥ z) with hFdef
  have hlin : Differentiable ℂ (fun z : Fin g → ℂ => h *ᵥ z) := by
    have hd := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin h)).differentiable
    simp only [LinearMap.coe_toContinuousLinearMap'] at hd
    exact hd
  have hF : IsTheta1 X bas idx w x L F := by
    refine ⟨(GlobalTheory.CanTh.differentiable_canTh hτ'.2 a₁ a₂).comp hlin, ?_⟩
    intro u hu
    obtain ⟨m, rfl⟩ := (hbL u).1 hu
    funext z
    have hxl : hx X bas idx x (z + (1 / 2 : ℂ) • pv X idx x (∑ j, m j • b j)) (pv X idx x (∑ j, m j • b j)) =
        hermForm (GlobalTheory.CanTh.imInv τ) (h *ᵥ z)
            ((fun i => (m (Sum.inl i) : ℂ)) + τ *ᵥ fun i => (m (Sum.inr i) : ℂ)) +
          1 / 2 * hermForm (GlobalTheory.CanTh.imInv τ)
            ((fun i => (m (Sum.inl i) : ℂ)) + τ *ᵥ fun i => (m (Sum.inr i) : ℂ))
            ((fun i => (m (Sum.inl i) : ℂ)) + τ *ᵥ fun i => (m (Sum.inr i) : ℂ)) := by
      rw [hhx, Matrix.mulVec_add, Matrix.mulVec_smul, hl]
      simp only [hermForm, GlobalTheory.CanTh.imInv, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hper := GlobalTheory.CanTh.canTh_add_period hτ'.1 hτ'.2 a₁ a₂ (fun i => m (Sum.inl i))
      (fun i => m (Sum.inr i))
      (l := (fun i => (m (Sum.inl i) : ℂ)) + τ *ᵥ fun i => (m (Sum.inr i) : ℂ)) rfl (h *ᵥ z)
    have key := thetaSign_mul_canonicalTheta_multiplier hL hw hw1 hbL' hb h₁ heps m
    simp only [Pi.smul_apply, smul_eq_mul, fock, hFdef]
    rw [hxl, Matrix.mulVec_add, hl, hper]
    generalize hermForm (GlobalTheory.CanTh.imInv τ) (h *ᵥ z)
      ((fun i => (m (Sum.inl i) : ℂ)) + τ *ᵥ fun i => (m (Sum.inr i) : ℂ)) = A
    generalize hermForm (GlobalTheory.CanTh.imInv τ)
      ((fun i => (m (Sum.inl i) : ℂ)) + τ *ᵥ fun i => (m (Sum.inr i) : ℂ))
      ((fun i => (m (Sum.inl i) : ℂ)) + τ *ᵥ fun i => (m (Sum.inr i) : ℂ)) = B
    have hE : cexp (-(((1 : ℕ) : ℂ) * Real.pi * (A + 1 / 2 * B))) *
        cexp (Real.pi * A + Real.pi / 2 * B) = 1 := by
      rw [← Complex.exp_add, Complex.exp_eq_one_iff]; exact ⟨0, by push_cast; ring⟩
    linear_combination (cexp (-(((1 : ℕ) : ℂ) * Real.pi * (A + 1 / 2 * B))) *
        cexp (Real.pi * A + Real.pi / 2 * B) * GlobalTheory.CanTh.canTh τ a₁ a₂ (h *ᵥ z)) * key +
      GlobalTheory.CanTh.canTh τ a₁ a₂ (h *ᵥ z) * hE
  have hF0 : F ≠ 0 := by
    intro hF0
    apply GlobalTheory.CanTh.canTh_ne_zero hτ'.1 hτ'.2 a₁ a₂
    funext ζ
    have hz := congr_fun hF0 (M₁ *ᵥ ζ)
    simp only [hFdef, Pi.zero_apply, Matrix.mulVec_mulVec, hh, Matrix.nonsing_inv_mul _ hM₁u,
      Matrix.one_mulVec] at hz
    simpa using hz
  obtain ⟨a, rfl⟩ := GlobalTheory.T.levelOne_theta_eq_smul_of_selfDual_lattice E r X g bas idx n hs hn w hw hw1 L hL x hxd θ F hθ hF hF0
  have hCd : C * h.det ^ (n / 2) ≠ 0 := mul_ne_zero hC (pow_ne_zero _ hdet.ne_zero)
  refine ⟨a ^ n * (C * h.det ^ (n / 2))⁻¹, fun z => ?_⟩
  rw [hthA z, _root_.mul_assoc (a ^ n), inv_mul_cancel_left₀ hCd]
  rw [show (∏ b, (a • F) (z b)) = a ^ n * ∏ b, F (z b) by
    simp [Finset.prod_mul_distrib, Finset.prod_const]]
  rfl
end GlobalTheory.Dict.VacProd
