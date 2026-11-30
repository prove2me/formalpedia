-- Prove2me | solution 1 for GlobalTheory.CuspCompare.constTerm_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:12:39.41351+00:00
-- url     : https://prove2.me/submissions/f4557b72-3a63-4da1-9878-3268c869d840

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentQuotientInvariantProbability
import Definitions.hex_8b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryGroupModelsEquiv
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
import Theorems.hex_92.hex_cf.Thm_GlobalTheory_CuspCompare_right_invariant
import Theorems.hex_fa.hex_ae.Thm_GlobalTheory_CuspCompare_quot_unique
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_79.hex_a0.Thm_GlobalTheory_RowLev_PlFrame_ActsAs_mul
import Theorems.hex_cd.hex_21.Thm_GlobalTheory_RowLev_Red_map_inv
import Theorems.hex_a8.hex_fd.Thm_GlobalTheory_UnipApprox_Cond_mul
import Theorems.hex_18.hex_42.Thm_GlobalTheory_UnipQuot_exists_domain
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory GlobalTheory.CuspCompare
open MeasureTheory Matrix
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [SecondCountableTopology H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
namespace GlobalTheory.CuspCompare
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (ι : H →* G) (hι : Topology.IsClosedEmbedding ι) (Γ N : Set G) (hN : N = Set.range ι) (hΓc : Γ.Countable)
    (hfin : ∀ K : Set G, IsCompact K → (K ∩ Γ).Finite) (Λ : Subgroup H) (hΛ : ∀ h, h ∈ Λ ↔ ι h ∈ Γ)
    (C : Set G) (hC : IsCompact C) (hcov : ∀ m ∈ N, ∃ γ ∈ Γ ∩ N, γ⁻¹ * m ∈ C)
    (μG : Measure G) [μG.IsOpenPosMeasure] (f : G → ℂ) (hf : Continuous f) (hi : ∀ γ ∈ Γ, ∀ y, f (γ * y) = f y) :
    (∀ (μ : Measure H) (𝓕 : Set H), μ.IsHaarMeasure → IsFundamentalDomain Λ 𝓕 μ →
        ∀ g, ∫ n in 𝓕, f (ι n * g) ∂μ = 0) ↔
      ∀ ν : Measure G, (IsFiniteMeasure ν ∧ ν ≠ 0 ∧ ν Nᶜ = 0 ∧
        ∀ f : G → ℂ, (∀ γ ∈ Γ ∩ N, ∀ y, f (γ * y) = f y) → ∀ n₀ ∈ N, ∫ m, f (m * n₀) ∂ν = ∫ m, f m ∂ν) →
        ∀ᵐ x ∂μG, ∫ m, f (m * x) ∂ν = 0 := by
  subst hN
  have hemb : MeasurableEmbedding ι := hι.measurableEmbedding
  have : Countable Λ := by
    refine (hΓc.preimage_of_injOn (f := ι) hι.injective.injOn).mono (s₁ := (Λ : Set H)) fun h hh => (hΛ h).1 hh
  have hfin' : ∀ K : Set H, IsCompact K → (K ∩ (Λ : Set H)).Finite := fun K hK =>
    ((hfin _ (hK.image hι.continuous)).preimage (f := ι) hι.injective.injOn).subset
      fun x hx => ⟨⟨x, hx.1, rfl⟩, (hΛ x).1 hx.2⟩
  have hC' := hι.isCompact_preimage hC
  obtain ⟨D, hDm, hDC, hD⟩ := GlobalTheory.UnipQuot.exists_domain Λ hfin' _ hC' fun m => by
    obtain ⟨_, ⟨h1, γ, rfl⟩, h2⟩ := hcov _ ⟨m, rfl⟩
    exact ⟨γ⁻¹, Λ.inv_mem ((hΛ γ).2 h1), by simpa using h2⟩
  have hinv : ∀ x, ∀ γ ∈ Λ, ∀ y, f (ι (γ * y) * x) = f (ι y * x) := fun x γ hγ y => by
    rw [map_mul, mul_assoc, hi _ ((hΛ γ).1 hγ)]
  constructor
  · rintro h ν ⟨h1, -, h2, h3⟩
    refine Filter.Eventually.of_forall fun x => ?_
    have e : (ν.comap ι).map ι = ν := by
      rw [hemb.map_comap]
      exact Measure.restrict_eq_self_of_ae_mem h2
    have : IsFiniteMeasure (ν.comap ι) := ⟨by
      rw [hemb.comap_apply]; exact measure_lt_top _ _⟩
    obtain ⟨c, hc⟩ := quot_unique Λ hfin' Measure.haar hC' hDm hDC hD (ν.comap ι) fun u hu g => by
      have := h3 (Function.extend ι u 0) ?_ (ι g) ⟨g, rfl⟩
      · rw [← e, hemb.integral_map, hemb.integral_map] at this
        simpa only [← map_mul, hι.injective.extend_apply] using this
      · rintro _ ⟨hγ, γ, rfl⟩ y
        by_cases hy : ∃ a, ι a = y
        · obtain ⟨a, rfl⟩ := hy
          rw [← map_mul, hι.injective.extend_apply, hι.injective.extend_apply, hu _ ((hΛ γ).2 hγ)]
        · rw [Function.extend_apply' _ _ _ hy, Function.extend_apply']
          · rfl
          · rintro ⟨a, ha⟩
            exact hy ⟨γ⁻¹ * a, by rw [map_mul, ha, map_inv, inv_mul_cancel_left]⟩
    rw [← e, hemb.integral_map, hc (fun m => f (ι m * x))
      (hf.comp (hι.continuous.mul continuous_const)).measurable (hinv x),
      h _ D inferInstance (IsFundamentalDomain.mk' hDm.nullMeasurableSet hD), smul_zero]
  · intro h μ 𝓕 hμ h𝓕 g
    have hfd : IsFundamentalDomain Λ D μ := IsFundamentalDomain.mk' hDm.nullMeasurableSet hD
    have htop : μ D < ⊤ := (measure_mono hDC).trans_lt hC'.measure_lt_top
    have := right_invariant Λ μ hDm hD htop.ne
    have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using htop⟩
    have h1 := h ((μ.restrict D).map ι) ⟨inferInstance, ?_, ?_, ?_⟩
    · simp only [hemb.integral_map] at h1
      have hc : Continuous fun x => ∫ m in D, f (ι m * x) ∂μ := by
        have := continuous_parametric_integral_of_continuous (μ := μ.restrict D)
          (f := fun (x : G) (m : H) => f (ι m * x))
          (hf.comp ((hι.continuous.comp continuous_snd).mul continuous_fst)) hC'
        rwa [Measure.restrict_restrict hC'.measurableSet, Set.inter_eq_right.2 hDC] at this
      have h2 := (hc.ae_eq_iff_eq μG continuous_zero).1 h1
      rw [h𝓕.setIntegral_eq hfd fun γ y => hinv g γ γ.2 y]
      exact congrFun h2 g
    · intro h0
      have := congrArg (fun m : Measure G => m Set.univ) h0
      simp only [hemb.map_apply] at this
      exact hfd.measure_ne_zero (NeZero.ne μ) (by simpa using this)
    · rw [hemb.map_apply]; simp
    · rintro u hu _ ⟨g, rfl⟩
      rw [hemb.integral_map, hemb.integral_map]
      have hfd' : IsFundamentalDomain Λ ((fun y => y * g⁻¹) ⁻¹' D) μ :=
        IsFundamentalDomain.mk' ((measurable_mul_const g⁻¹) hDm).nullMeasurableSet fun x => by
          have := hD (x * g⁻¹)
          simpa [Subgroup.smul_def, mul_assoc] using this
      have h1 := (measurableEmbedding_mulRight g).setIntegral_map (μ := μ) (fun m => u (ι m))
        ((fun y => y * g⁻¹) ⁻¹' D)
      have h2 : (fun y : H => y * g) ⁻¹' ((fun y => y * g⁻¹) ⁻¹' D) = D := by
        ext y; simp
      rw [map_mul_right_eq_self μ g, h2] at h1
      simp only [← map_mul]
      rw [← h1]
      exact hfd'.setIntegral_eq hfd fun γ x => by
        show u (ι ((γ : H) * x)) = _
        rw [map_mul, hu _ ⟨(hΛ γ).1 γ.2, γ, rfl⟩]
end GlobalTheory.CuspCompare
