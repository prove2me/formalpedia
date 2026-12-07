-- Prove2me | solution 2 for Gp91.CompanionTheory.FamilyDerivativeExpansion.BeL.isBeL_of_normalised_on_orbitSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:13.294031+00:00
-- url     : https://prove2.me/submissions/bef1cb45-c618-44be-8600-7b91103a0e5f

import Mathlib
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_d2.hex_df.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentEstimate
import Definitions.hex_69.hex_4c.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselGapIntegrabilityStatement
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_2b.hex_f6.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselGapExistsFunctional
import Theorems.hex_1a.hex_57.Thm_Gp91_CompanionTheory_FamilyDerivativeExpansion_BeL_eq_zero_of_rankOne
import Theorems.hex_f4.hex_da.Thm_Gp91_CompanionTheory_FamilyDerivativeExpansion_BeL_exists_normalised_bessel_map
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_24.hex_33.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_bessel_smul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_1f.hex_e9.Thm_Formalism_FourierDecayAlt_P_bessel_ne_zero_of_cyclic_orbit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0b.hex_0d.Thm_Gp91_CompanionTheory_FamilyDerivativeExpansion_Kap_bessel_add
import Theorems.hex_f5.hex_2f.Thm_Gp91_GlobalTheory_T_discreteSeries_unitary_smooth_basic
import Theorems.hex_bf.hex_97.Thm_PI_UnitaryGroupMassFormula_LowSmooth_isKFinHpk_of_lowUnit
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.CompanionTheory Gp91.CompanionTheory.FamilyDerivativeExpansion Gp91.CompanionTheory.FamilyDerivativeExpansion.BeL
namespace Gp91.CompanionTheory.FamilyDerivativeExpansion.BeL
theorem _root_.solution : HypsG → ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (h : ℝ) (R : Rep k r) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (u : ℕ → ℝ) (μW μN μG νq : Measure (Formalism.QuantumDeterminants.Mt k r)) (w₀ : R.H) (l : R.H → Wp), R.IsDG ε mu → Formalism.QuantumDeterminants.GapAtLeast ε mu h → GapOK k r h → SideG k r z π u μW μN μG νq → PI.UpqRep.IsLowUnitH k r ε mu R.σ w₀ → IsBes R z π l → (∀ x ∈ DDsp R.σ w₀, ∀ y ∈ DDsp R.σ w₀, be z Formalism.QuantumDeterminants.cStd π R.σ μW μN x y = (innerSL ℂ (l y)).smulRight (l x)) → IsBeL R z π μW μN l := by
  intro hH k r ε mu h R Wp _ _ _ _ z π u μW μN μG νq w₀ l hds hgap hok hside hlow hB hDD
  obtain ⟨l₀, hB₀, h₀⟩ := exists_normalised_bessel_map hH k r ε mu h R Wp z π u μW μN μG νq hds hgap hok hside
  have hKF : PI.KFinSmooth := hH.1.2.2.1
  have hCyc : PI.SmoothCyc := hH.2.1
  have hsm : ∀ v ∈ R.TK, v ∈ R.sm := (GlobalTheory.T.discreteSeries_unitary_smooth_basic hKF k r ε mu R hds).2.2.2.2.1
  have hwK : R.KFin w₀ := PI.UnitaryGroupMassFormula.LowSmooth.isKFinHpk_of_lowUnit hlow
  have hle : ∀ x ∈ DDsp R.σ w₀, x ∈ R.TK := by
    intro x hx
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, hg, w₀, hwK, rfl⟩
  have hnz := Formalism.FourierDecayAlt.P.bessel_ne_zero_of_cyclic_orbit hCyc hKF k r ε mu R.H R.σ w₀ Wp z Formalism.QuantumDeterminants.cStd π hds.1 hds.2 hlow
  have hcmp : ∀ x ∈ DDsp R.σ w₀, ∀ y ∈ DDsp R.σ w₀,
      (innerSL ℂ (l y)).smulRight (l x) = (innerSL ℂ (l₀ y)).smulRight (l₀ x) :=
    fun x hx y hy => (hDD x hx y hy).symm.trans (h₀ x (hsm x (hle x hx)) y (hle y hy)).2
  refine ⟨hB, fun w hw v hv => ⟨(h₀ w hw v hv).1, ?_⟩⟩
  rw [(h₀ w hw v hv).2]
  by_cases hz : ∀ x ∈ DDsp R.σ w₀, l x = 0
  · have hl : ∀ x ∈ DDsp R.σ w₀, l₀ x = 0 := by
      intro x hx
      apply eq_zero_of_rankOne
      rw [← hcmp x hx x hx, hz x hx]
      simp
    rw [hnz l₀ hB₀ hl w hw, hnz l hB hz w hw]
    simp
  · push Not at hz
    obtain ⟨y, hy, hy0⟩ := hz
    have hyy : ⟪l y, l y⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hy0
    set c : ℂ := (⟪l y, l y⟫_ℂ)⁻¹ * ⟪l₀ y, l y⟫_ℂ with hc
    have h1 : ∀ x ∈ DDsp R.σ w₀, l x = c • l₀ x := by
      intro x hx
      have := congrArg (fun T : Wp →L[ℂ] Wp => T (l y)) (hcmp x hx y hy)
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] at this
      rw [hc, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hyy, one_smul]
    have h2 : ∀ x ∈ R.sm, l x = c • l₀ x := by
      intro x hx
      have := hnz _ (Kap.bessel_add hB (Formalism.FourierDecayAlt.P.DDSmoothness.bessel_smul hB₀ (-c)))
        (fun x hx => by rw [h1 x hx, neg_smul, add_neg_cancel]) x hx
      simpa only [neg_smul, add_neg_eq_zero] using this
    have h3 : starRingEnd ℂ c * c = 1 := by
      have h4 := congrArg (fun T : Wp →L[ℂ] Wp => T (l₀ y)) (hcmp y hy y hy)
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] at h4
      have hl0 : l₀ y ≠ 0 := fun e => hy0 (by rw [h1 y hy, e, smul_zero])
      rw [h1 y hy, inner_smul_left, smul_smul] at h4
      have h5 := smul_left_injective ℂ hl0 h4
      have h6 : ⟪l₀ y, l₀ y⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hl0
      apply mul_right_cancel₀ h6
      linear_combination h5
    rw [h2 w hw, h2 v (hsm v hv)]
    ext ξ
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left, smul_smul]
    congr 1
    linear_combination (-⟪l₀ v, ξ⟫_ℂ) * h3
end Gp91.CompanionTheory.FamilyDerivativeExpansion.BeL
