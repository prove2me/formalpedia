-- Prove2me | solution 1 for GlobalTheory.SgInf.OO_eq_inv_deg_smul_Iint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:24:45.154902+00:00
-- url     : https://prove2.me/submissions/0112a534-5cd5-4852-bbd5-4e834df238df

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_99.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOrbitOpNormIntegralFiniteOnCompactRegularStatement
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselConstantBoundsOfGeTwoNPowFiveStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_d8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitianStatement
import Definitions.hex_56.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOrbitalIntegralEqInvDegSmul
import Theorems.hex_8e.hex_a3.Thm_GlobalTheory_SgInf_OrbSchur_isUnit_det
import Theorems.hex_c4.hex_0f.Thm_GlobalTheory_SgInf_OrbSchur_continuousOn_matInv
import Theorems.hex_de.hex_b9.Thm_GlobalTheory_SgInf_OrbSchur_haar_ae
import Theorems.hex_e5.hex_a6.Thm_GlobalTheory_SgInf_OrbSchur_rankOneInnerOperator_smul_smul
import Theorems.hex_8e.hex_b4.Thm_GlobalTheory_SgInf_OrbSchur_integral_prod_rankOneInnerOperator
import Theorems.hex_06.hex_c9.Thm_GlobalTheory_SgInf_OrbSchur_coef_mul_right
import Theorems.hex_fe.hex_8e.Thm_GlobalTheory_SgInf_OrbSchur_DD_stable
import Theorems.hex_29.hex_6b.Thm_GlobalTheory_SgInf_OrbSchur_integral_coef_translate
import Theorems.hex_1d.hex_81.Thm_GlobalTheory_SgInf_OrbSchur_integrable_triple
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0d.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_cloud
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_node
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_cloud
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_node
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_SgInf_Decay_mono
import Theorems.hex_74.hex_ce.Thm_GlobalTheory_SgInf_mem_DD
import Theorems.hex_bb.hex_10.Thm_GlobalTheory_T_besselForm_converges_equivariant_hermitian
import Theorems.hex_e6.hex_9c.Thm_GlobalTheory_T_besselSubgroupRepTwisted_isUnitaryRep
import Theorems.hex_81.hex_12.Thm_GlobalTheory_T_bessel_subgroups_closed_unitaryW_compact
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
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_node
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_node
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
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory.SgInf.OrbSchur
namespace GlobalTheory.SgInf
theorem _root_.solution : ∀ (k r : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [CompleteSpace Wp] {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [CompleteSpace Wq] (σ : Mat k r → (H →L[ℂ] H)) (w : H) (a : ℝ) (μG : Measure (Mt k r)) (d : ℝ) (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (μS : Measure (Mt k r)) (z' : Fin (2 * r + k + 1) → ℂ) (c' : Fin r → ℂ) (π' : Mat k r → (Wq →L[ℂ] Wq)) (μS' : Measure (Mt k r)) , Std σ w a μG d → Side z π μS → Side z' π' μS' → ∀ w₀ ∈ DD σ w, ∀ w₀' ∈ DD σ w, ∀ (ξ : Wp) (ξ' : Wq), ∀ γ ∈ Greg k r z z', Integrable (fun p : Mt k r × Mt k r => coef σ w₀' w₀ (Matrix.of (act2 γ p)) • rk1 (PiS (psiGen k r z c) π (Matrix.of p.1)⁻¹ ξ) (PiS (psiGen k r z' c') π' (Matrix.of p.2)⁻¹ ξ')) (μS.prod μS') ∧ Integrable (fun x : Mt k r => rk1 ((Afun (psiGen k r z c) π μS σ w w₀ ξ) (Matrix.of x)) ((Afun (psiGen k r z' c') π' μS' σ w w₀' ξ') (γ⁻¹ * Matrix.of x))) μG ∧ OO μG (Afun (psiGen k r z c) π μS σ w w₀ ξ) (Afun (psiGen k r z' c') π' μS' σ w w₀' ξ') γ = (d : ℂ)⁻¹ • Iint (psiGen k r z c) (psiGen k r z' c') π π' μS μS' σ w₀' w₀ ξ ξ' γ := by
  intro k r H _ _ _ Wp _ _ _ _ Wq _ _ _ _ σ w a μG d z c π μS z' c' π' μS' hstd hsd hsd' w₀ hw₀ w₀' hw₀'
    ξ ξ' γ hγ
  have hD := GlobalTheory.T.besselForm_converges_equivariant_hermitian k r σ w a μG d z c π μS hstd hsd
  have hD' := GlobalTheory.T.besselForm_converges_equivariant_hermitian k r σ w a μG d z' c' π' μS' hstd hsd'
  obtain ⟨hz, hT, hπ, hS, -⟩ := hsd
  obtain ⟨hz', hT', hπ', hS', -⟩ := hsd'
  obtain ⟨hG, -, -, hSc, -⟩ := GlobalTheory.T.bessel_subgroups_closed_unitaryW_compact k r z hz hT
  obtain ⟨-, -, -, hSc', -⟩ := GlobalTheory.T.bessel_subgroups_closed_unitaryW_compact k r z' hz' hT'
  obtain ⟨-, hP, -⟩ := GlobalTheory.T.besselSubgroupRepTwisted_isUnitaryRep k r z c π hz hT hπ
  obtain ⟨-, hP', -⟩ := GlobalTheory.T.besselSubgroupRepTwisted_isUnitaryRep k r z' c' π' hz' hT' hπ'
  have hI := integrable_triple hstd hz hT hz' hT' hS hS'
    (f := fun s => PiS (psiGen k r z c) π s⁻¹ ξ) (f' := fun s => PiS (psiGen k r z' c') π' s⁻¹ ξ')
    ((hP.2.2 ξ).comp (continuousOn_matInv.mono hSc.1) fun s hs => hSc.2.2.2.2 s hs)
    ((hP'.2.2 ξ').comp (continuousOn_matInv.mono hSc'.1) fun s hs => hSc'.2.2.2.2 s hs)
    (fun s hs => (hP.2.1 _ (hSc.2.2.2.2 s hs) ξ).le) (fun s hs => (hP'.2.1 _ (hSc'.2.2.2.2 s hs) ξ').le)
    hw₀ hw₀' hγ
  obtain ⟨hk, hσ, -, hw, hμ, hSch, ha, hdec, -⟩ := hstd
  have := hμ.1
  have := hS.1
  have := hS'.1
  have hγG : γ ∈ GG k r := hγ.1
  have hγi := hG.2.2.2.2 γ hγG
  have hst := DD_stable hG hσ w
  have hwD : w ∈ DD σ w := by
    have := mem_DD σ w hG.2.2.1
    rwa [hσ.1.1] at this
  have hP12 : ∀ᵐ p ∂(μS.prod μS'), (Matrix.of p.1 : Mat k r) ∈ Sset k r z ∧
      (Matrix.of p.2 : Mat k r) ∈ Sset k r z' :=
    (Measure.quasiMeasurePreserving_fst.ae (haar_ae hS)).and
      (Measure.quasiMeasurePreserving_snd.ae (haar_ae hS'))
  set F : (Mt k r × Mt k r) × Mt k r → (Wq →L[ℂ] Wp) := fun q =>
      (coef σ w w₀ (Matrix.of q.1.1 * Matrix.of q.2) *
        star (coef σ w w₀' (Matrix.of q.1.2 * γ⁻¹ * Matrix.of q.2))) •
        rk1 (PiS (psiGen k r z c) π (Matrix.of q.1.1)⁻¹ ξ) (PiS (psiGen k r z' c') π' (Matrix.of q.1.2)⁻¹ ξ')
    with hF
  have hL : (fun p => ∫ x, F (p, x) ∂μG) =ᵐ[μS.prod μS'] fun p => (d : ℂ)⁻¹ •
      (coef σ w₀' w₀ (Matrix.of (act2 γ p)) • rk1 (PiS (psiGen k r z c) π (Matrix.of p.1)⁻¹ ξ)
        (PiS (psiGen k r z' c') π' (Matrix.of p.2)⁻¹ ξ')) := by
    filter_upwards [hP12] with p hp
    simp only [hF]
    rw [integral_smul_const, integral_coef_translate hG hσ hμ hSch hw w₀ w₀' (hSc.1 hp.1)
      (hG.2.2.2.1 _ (hSc'.1 hp.2) _ hγi), Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_det hγG), ← Matrix.mul_assoc, mul_smul]
    rfl
  have hR : (fun x => ∫ p, F (p, x) ∂(μS.prod μS')) =ᵐ[μG] fun x =>
      rk1 ((Afun (psiGen k r z c) π μS σ w w₀ ξ) (Matrix.of x))
        ((Afun (psiGen k r z' c') π' μS' σ w w₀' ξ') (γ⁻¹ * Matrix.of x)) := by
    filter_upwards [haar_ae hμ] with x hx
    have hx' := hG.2.2.2.1 _ hγi _ hx
    have i1 := (hD _ hst hdec _ (hst _ hx w hwD) w₀ hw₀).1
    have i2 := (hD' _ hst hdec _ (hst _ hx' w hwD) w₀' hw₀').1
    unfold Afun be
    rw [ContinuousLinearMap.integral_apply i1, ContinuousLinearMap.integral_apply i2,
      ← integral_prod_rankOneInnerOperator (i1.apply_continuousLinearMap ξ) (i2.apply_continuousLinearMap ξ')]
    refine integral_congr_ae ?_
    filter_upwards [hP12] with p hp
    simp only [hF, _root_.smul_apply]
    rw [rankOneInnerOperator_smul_smul, coef_mul_right hσ _ _ (hSc.1 hp.1) hx, coef_mul_right hσ _ _ (hSc'.1 hp.2) hx',
      Matrix.mul_assoc]
  have hd : (d : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hSch.1.ne')
  refine ⟨(integrable_smul_iff hd _).1 (hI.integral_prod_left.congr hL),
    hI.integral_prod_right.congr hR, ?_⟩
  unfold OO Iint
  rw [← integral_congr_ae hR, ← integral_smul, ← integral_congr_ae hL]
  exact (integral_integral_swap (f := fun p x => F (p, x)) hI).symm
end GlobalTheory.SgInf
