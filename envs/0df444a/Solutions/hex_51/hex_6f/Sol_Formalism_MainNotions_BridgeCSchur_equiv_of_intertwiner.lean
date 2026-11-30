-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSchur.equiv_of_intertwiner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T10:08:59.689649+00:00
-- url     : https://prove2.me/submissions/01e4e7bf-8d7d-47d2-842d-278725da8311

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Theorems.hex_d2.hex_f7.Thm_Formalism_MainNotions_BridgeCSchur_schur_bounded
import Theorems.hex_12.hex_91.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inner_left
import Theorems.hex_42.hex_ee.Thm_Formalism_MainNotions_BridgeCSchur_star_rho
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MeasurableInv G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {μ : Measure G} {ρ : G → (H →L[ℂ] H)} {ρ' : G → (H' →L[ℂ] H')}
namespace Formalism.MainNotions.BridgeCSchur
theorem _root_.solution (h : SqRep μ ρ) (h' : SqRep μ ρ')
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hirr' : ∀ S : Submodule ℂ H', IsClosed (S : Set H') → (∀ g, ∀ v ∈ S, ρ' g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (B : H' →L[ℂ] H) (htw : ∀ a w', B (ρ' a w') = ρ a (B w')) (hB : B ≠ 0) :
    ∃ U : H ≃ₗᵢ[ℂ] H', ∀ g v, U (ρ g v) = ρ' g (U v) := by
  have hadj : ∀ a (x : H), (ContinuousLinearMap.adjoint B) (ρ a x)
      = ρ' a ((ContinuousLinearMap.adjoint B) x) := by
    intro a x
    apply ext_inner_left ℂ
    intro y
    have e1 : ⟪B y, ρ a x⟫_ℂ = ⟪ρ a⁻¹ (B y), x⟫_ℂ := by
      rw [h.inner_left a⁻¹ (B y), inv_inv]
    have e2 : ⟪y, ρ' a ((ContinuousLinearMap.adjoint B) x)⟫_ℂ
        = ⟪ρ' a⁻¹ y, (ContinuousLinearMap.adjoint B) x⟫_ℂ := by
      rw [h'.inner_left a⁻¹ y, inv_inv]
    rw [ContinuousLinearMap.adjoint_inner_right, e1, ← htw, e2, ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨c, hc⟩ := schur_bounded (Set.range ρ')
    (by
      rintro _ ⟨a, rfl⟩
      exact ⟨a⁻¹, (star_rho h' a).symm⟩)
    (fun S hS hinv => hirr' S hS (fun g x hx => hinv (ρ' g) ⟨g, rfl⟩ x hx))
    ((ContinuousLinearMap.adjoint B).comp B)
    (by
      rintro _ ⟨a, rfl⟩
      show (ContinuousLinearMap.adjoint B).comp B * ρ' a = ρ' a * (ContinuousLinearMap.adjoint B).comp B
      ext w
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply, htw, hadj])
  have hnorm : ∀ w : H', ((‖B w‖ ^ 2 : ℝ) : ℂ) = c * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    intro w
    have e1 : ⟪w, ((ContinuousLinearMap.adjoint B).comp B) w⟫_ℂ = ⟪B w, B w⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [hc, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e1
    push_cast
    exact e1.symm
  obtain ⟨w₀, hw₀⟩ : ∃ w, B w ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hB (ContinuousLinearMap.ext hcon)
  have hw₀' : w₀ ≠ 0 := fun h0 => hw₀ (by rw [h0, map_zero])
  obtain ⟨r, hr, hBr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ w, ‖B w‖ = r * ‖w‖ := by
    have hw0 : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀'
    have hBw0 : 0 < ‖B w₀‖ := norm_pos_iff.2 hw₀
    refine ⟨‖B w₀‖ / ‖w₀‖, div_pos hBw0 hw0, fun w => ?_⟩
    have hc' : c = (((‖B w₀‖ / ‖w₀‖) ^ 2 : ℝ) : ℂ) := by
      have h0 := hnorm w₀
      have hne : ((‖w₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_pos hw0 2).ne'
      rw [div_pow, Complex.ofReal_div, eq_div_iff hne, h0]
    have hreal : ‖B w‖ ^ 2 = (‖B w₀‖ / ‖w₀‖) ^ 2 * ‖w‖ ^ 2 := by
      have h1 := hnorm w
      rw [hc'] at h1
      exact_mod_cast h1
    calc ‖B w‖ = Real.sqrt (‖B w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt ((‖B w₀‖ / ‖w₀‖ * ‖w‖) ^ 2) := by rw [hreal, mul_pow]
      _ = ‖B w₀‖ / ‖w₀‖ * ‖w‖ := Real.sqrt_sq (mul_nonneg (div_pos hBw0 hw0).le (norm_nonneg _))
  let V : H' →ₗᵢ[ℂ] H :=
    { toLinearMap := ((((r⁻¹ : ℝ) : ℂ) • B : H' →L[ℂ] H) : H' →ₗ[ℂ] H)
      norm_map' := fun w => by
        show ‖(((r⁻¹ : ℝ) : ℂ) • B) w‖ = ‖w‖
        rw [ContinuousLinearMap.smul_apply, norm_smul, hBr w, Complex.norm_real, Real.norm_eq_abs,
          abs_inv, abs_of_pos hr, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] }
  have hVtw : ∀ a w, V (ρ' a w) = ρ a (V w) := by
    intro a w
    show (((r⁻¹ : ℝ) : ℂ) • B) (ρ' a w) = ρ a ((((r⁻¹ : ℝ) : ℂ) • B) w)
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, htw, map_smul]
  have hsurj : Function.Surjective V := by
    have hcl : IsClosed (Set.range V) := by
      first
      | exact V.isometry.antilipschitz.isClosed_range V.isometry.uniformContinuous
      | exact V.isometry.isClosedEmbedding.isClosed_range
    let S : Submodule ℂ H := LinearMap.range V.toLinearMap
    have hS : (S : Set H) = Set.range V := by
      first
      | exact LinearMap.coe_range _
      | exact LinearMap.range_coe _
      | (ext x; exact LinearMap.mem_range)
    have hinv : ∀ g, ∀ x ∈ S, ρ g x ∈ S := by
      intro g x hx
      obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hx
      exact LinearMap.mem_range.2 ⟨ρ' g w, hVtw g w⟩
    rcases hirr S (by rw [hS]; exact hcl) hinv with hbot | htop
    · exfalso
      have hm : V.toLinearMap w₀ ∈ S := LinearMap.mem_range_self _ w₀
      rw [hbot, Submodule.mem_bot] at hm
      have h0 : V w₀ = 0 := hm
      have hn := V.norm_map w₀
      rw [h0, norm_zero] at hn
      exact hw₀' (norm_eq_zero.1 hn.symm)
    · intro x
      have hx : x ∈ S := by
        rw [htop]
        exact Submodule.mem_top
      obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hx
      exact ⟨w, hw⟩
  let E : H' ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective V hsurj
  have hE : ∀ x, E x = V x := fun x => by
    first
    | rfl
    | simp [E]
  refine ⟨E.symm, fun g v => E.injective ?_⟩
  rw [LinearIsometryEquiv.apply_symm_apply, hE, hVtw, ← hE, LinearIsometryEquiv.apply_symm_apply]
end Formalism.MainNotions.BridgeCSchur
