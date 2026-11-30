-- Prove2me | solution 1 for Formalism.L2.Th1.H.KernelRatio_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:12:29.268187+00:00
-- url     : https://prove2.me/submissions/7a087f74-f46c-4b0e-a4dc-d24de98dcd72

import Definitions.hex_65.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactAltForm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_09.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyPhaseQuadratic
import Definitions.hex_ba.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_GaussSumEighthPower
import Definitions.hex_66.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_UnitaryEighthOf
import Definitions.hex_04.hex_09.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexEqAbsDetReal
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_d4.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_FinitelyGeneratedModPow
import Theorems.hex_55.hex_9f.Thm_Formalism_L2_Th1_H_KR_isLat_stdLat
import Theorems.hex_6f.hex_2a.Thm_Formalism_L2_Th1_H_KR_isLat_of_comm
import Theorems.hex_69.hex_b0.Thm_Formalism_L2_Th1_H_KR_relIdx_trans
import Theorems.hex_92.hex_b5.Thm_Formalism_L2_Th1_H_KR_imgLat_trans
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_a5.hex_44.Thm_Formalism_L2_Th1_H_TripleEighth_proof
import Theorems.hex_82.hex_21.Thm_Formalism_L2_Th1_H_TripleFormula_proof
import Theorems.hex_2b.hex_48.Thm_Formalism_L2_Th1_H_UnitaryEighth_of
import Theorems.hex_ee.hex_3d.Thm_Formalism_L2_Th1_H_UnitaryGauss_of
import Theorems.hex_3c.hex_93.Thm_Formalism_L2_Th1_H_gaussSumEighthPower
import Theorems.hex_98.hex_eb.Thm_Formalism_L2_Th1_H_interTh
import Theorems.hex_e0.hex_0e.Thm_Formalism_L2_Th1_H_isSemiChar_congr
import Theorems.hex_f8.hex_95.Thm_Formalism_L2_Th1_H_lineTransport
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist
import Theorems.hex_d7.hex_8b.Thm_Formalism_L2_Th1_H_stdHBasic
import Theorems.hex_d9.hex_24.Thm_Formalism_L2_Th1_H_stdSelfDual
import Theorems.hex_b7.hex_e1.Thm_Formalism_L2_Th1_H_stdSemiChar
import Theorems.hex_81.hex_4b.Thm_Formalism_L2_Th1_H_thStd
import Theorems.hex_d4.hex_f4.Thm_Formalism_L2_Th1_H_unitary_index
import Theorems.hex_65.hex_27.Thm_P2M_Formalism_L2_Th1_H_product_theta_mem__287cef1bc27a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open KR
namespace Formalism.L2.Th1.H
theorem _root_.solution (hC : UnitaryConstant) : KernelRatio := by
  intro L ω₀ n _ _ h Λ α β g₀ g₁ D0 D1 hfix
  have hE : UnitaryEighth := UnitaryEighth_of hC (UnitaryGauss_of gaussSumEighthPower) unitary_index
  obtain ⟨H, hHdef⟩ : ∃ H : Sesq (Fin 4 × n → ℂ), H = stdH L (Fin 4 × n) := ⟨_, rfl⟩
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : AddSubgroup (Fin 4 × n → ℂ), Λ₀ = stdLat L (Fin 4 × n) := ⟨_, rfl⟩
  obtain ⟨Λa, hΛa⟩ : ∃ Λa : AddSubgroup (Fin 4 × n → ℂ),
    Λa = imgLat (g₀ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ) := ⟨_, rfl⟩
  obtain ⟨Λb, hΛb⟩ : ∃ Λb : AddSubgroup (Fin 4 × n → ℂ),
    Λb = imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : (Fin 4 × n → ℂ) ≃ₗ[ℂ] (Fin 4 × n → ℂ), δ = g₀.symm.trans g₁ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : (Fin 4 × n → ℂ) → ℂ, F = F0 L ω₀ (Fin 4 × n) := ⟨_, rfl⟩
  have hHerm : IsHerm H := hHdef ▸ (stdHBasic L (Fin 4 × n)).2.1
  have hPos : IsPosDef H := hHdef ▸ (stdHBasic L (Fin 4 × n)).2.2
  have hδap : ∀ x, δ x = g₁ (g₀.symm x) := fun x => by rw [hδ]; rfl
  have hδsy : ∀ x, δ.symm x = g₀ (g₁.symm x) := fun x => by rw [hδ]; rfl
  have hδΛ : imgLat (δ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) Λa = Λb := by
    rw [hΛa, ← imgLat_trans, hΛb, hδ]
    congr 2
    ext x
    simp

  have i0a : relIdx Λ₀ Λa ≠ 0 := by rw [hΛ₀, hΛa]; exact D0.idx₁
  have ia0 : relIdx Λa Λ₀ ≠ 0 := by rw [hΛ₀, hΛa]; exact D0.idx₂
  have i0b : relIdx Λ₀ Λb ≠ 0 := by rw [hΛ₀, hΛb]; exact D1.idx₁
  have ib0 : relIdx Λb Λ₀ ≠ 0 := by rw [hΛ₀, hΛb]; exact D1.idx₂
  have iab : relIdx Λa Λb ≠ 0 := relIdx_trans ia0 i0b
  have iba : relIdx Λb Λa ≠ 0 := relIdx_trans ib0 i0a

  have sd0 : IsSelfDual H Λ₀ := by rw [hHdef, hΛ₀]; exact stdSelfDual L _
  have sda : IsSelfDual H Λa := by rw [hHdef, hΛa]; exact D0.selfDual
  have sdb : IsSelfDual H Λb := by rw [hHdef, hΛb]; exact D1.selfDual
  have sc0 : IsSemiChar H Λ₀ β := by
    rw [hHdef, hΛ₀]
    exact isSemiChar_congr _ _ _ _ D0.betaStd (stdSemiChar L ω₀ (Fin 4 × n) D0.per)
  have sca : IsSemiChar H Λa β := by rw [hHdef, hΛa]; exact D0.betaSemi
  have scb : IsSemiChar H Λb β := by rw [hHdef, hΛb]; exact D1.betaSemi
  have hLat0 : IsLat Λ₀ := by rw [hΛ₀]; exact isLat_stdLat L _
  have hLata : IsLat Λa := isLat_of_comm hLat0 ia0 i0a

  have hiso : IsIsom H H (δ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) := by
    intro x y
    have h1 := D1.isom (g₀.symm x) (g₀.symm y)
    have h0 := D0.isom (g₀.symm x) (g₀.symm y)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h0 h1 ⊢
    rw [hδap, hδap, hHdef, h1, h0]
  have hinj : Function.Injective
      ((LinearMap.id - (δ.symm : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ))) :
        (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : x = g₀ (g₁.symm x) := by
      have : x - δ.symm x = 0 := hx
      rw [sub_eq_zero, hδsy] at this
      exact this
    have h2 : g₁.symm x = 0 := hfix _ (by rw [← h1]; simp)
    simpa using congrArg g₁ h2
  obtain ⟨Ae, hAe⟩ : ∃ Ae : (Fin 4 × n → ℂ) ≃ₗ[ℂ] (Fin 4 × n → ℂ), ∀ x, Ae x = x - δ.symm x :=
    ⟨LinearEquiv.ofInjectiveEndo _ hinj, fun x => rfl⟩
  have hU : UnitaryData H Λa β δ Ae :=
    { herm := hHerm
      pos := hPos
      selfDual := sda
      semi := sca
      isom := hiso
      semi' := by rw [hδΛ]; exact scb
      inv := by
        intro x _
        rw [hδap, D1.betaAlpha, ← D0.betaAlpha, LinearEquiv.apply_symm_apply]
      idx₁ := by rw [hδΛ]; exact iba
      idx₂ := by rw [hδΛ]; exact iab
      cay := hAe }

  obtain ⟨hFmem, hF1⟩ := product_theta_mem' L ω₀ (Fin 4 × n) D0.per D0.half β D0.betaStd
  rw [← hF, ← hHdef, ← hΛ₀] at hFmem
  rw [← hF] at hF1
  have hFne : F ≠ 0 := by
    intro h0
    rw [h0] at hF1
    simp at hF1
  have hFline : ∀ G ∈ Th H β Λ₀, ∃ c : ℂ, G = c • F := by
    intro G hG
    rw [hHdef, hΛ₀] at hG
    exact ⟨G 0, hF ▸ thStd L ω₀ _ D0.per D0.half β D0.betaStd G hG⟩
  obtain ⟨hGa0, hGaline⟩ := lineTransport (Fin 4 × n → ℂ) H hHerm Λ₀ Λa β sd0 sda sc0 sca i0a ia0 F hFmem
    hFne hFline
  have hGamem : inter H β Λ₀ Λa F ∈ Th H β Λa := interTh _ H hHerm Λ₀ Λa β sca i0a F hFmem
  have hLine : AtMostLine H β Λa := by
    intro θ hθ hθ0 G hG
    obtain ⟨a, ha⟩ := hGaline θ hθ
    obtain ⟨b, hb⟩ := hGaline G hG
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hθ0 (by rw [ha, zero_smul])
    exact ⟨b * a⁻¹, by rw [ha, hb, smul_smul, inv_mul_cancel_right₀ ha0]⟩

  have hidxA : relIdx (latA Λa δ Ae) Λa ≠ 0 := by
    obtain ⟨-, hidx⟩ := unitary_index _ H Λa β δ Ae hLata hU
    intro h0
    rw [h0] at hidx
    have hdt0 : LinearMap.det (Ae : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) ≠ 0 :=
      (LinearEquiv.isUnit_det' Ae).ne_zero
    have h1 : (relIdx (imgLat (δ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) Λa) Λa : ℝ) ≠ 0 := by
      exact_mod_cast hU.idx₁
    have h2 : ‖LinearMap.det (Ae : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ))‖ ^ 2 ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.mpr hdt0)
    exact mul_ne_zero h1 h2 (by simpa using hidx.symm)
  obtain ⟨S, hS⟩ := (repsExist _ _ _ hidxA).1
  have hconst := hC _ H Λa β δ Ae hLata hU hLine S hS _ hGamem
  have hc8 := hE _ H Λa β δ Ae hLata hU hLine _ hGamem hGa0 _ hconst
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (‖LinearMap.det (Ae : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ))‖ : ℂ)
      / LinearMap.det (Ae : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) * gaussC H β Ae S := ⟨_, rfl⟩
  rw [← hc] at hconst hc8
  rw [hδΛ] at hconst

  have hT : TripleData H β Λ₀ Λa Λb :=
    { herm := hHerm, sd₁ := sd0, sd₂ := sda, sd₃ := sdb, sc₁ := sc0, sc₂ := sca, sc₃ := scb
      i₁₂ := i0a, i₂₁ := ia0, i₁₃ := i0b, i₃₁ := ib0, i₂₃ := iab, i₃₂ := iba }
  obtain ⟨S₂, hS₂⟩ := (repsExist _ _ _ i0a).1
  obtain ⟨S₃, hS₃⟩ := (repsExist _ _ _ iab).1
  have hμ8 := TripleEighth_proof _ H β Λ₀ Λa Λb hT ⟨F, hFmem.2, hFne⟩ S₂ S₃ hS₂ hS₃
  have hμ := TripleFormula_proof _ H β Λ₀ Λa Λb hT S₂ S₃ hS₂ hS₃ F hFmem.2
  refine ⟨c * tripleMu H β Λ₀ Λa Λb S₂ S₃, ?_, ?_⟩
  · rw [mul_pow, hμ8, mul_one, hc8, hδ]
  · funext z
    have h1 := congrFun hconst (g₁ z)
    simp only [pullInv, Pi.smul_apply, smul_eq_mul, hδsy, LinearEquiv.symm_apply_apply, hμ] at h1
    simp only [kernel4, Pi.smul_apply, smul_eq_mul]
    rw [← hHdef, ← hΛ₀, ← hΛa, ← hΛb, ← hF, h1, mul_assoc]
end Formalism.L2.Th1.H
