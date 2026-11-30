-- Prove2me | solution 1 for GlobalTheory.Ker.TorusMean.integral_eq_mean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:09:47.232793+00:00
-- url     : https://prove2.me/submissions/754e6974-1b0b-443a-878a-51089b97fa77

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_de.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpaceStatement
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompactStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_2a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaInnerProductEqRealTorusMean
import Theorems.hex_49.hex_16.Thm_GlobalTheory_Ker_TorusMean_mem_tube
import Theorems.hex_da.hex_b6.Thm_GlobalTheory_Ker_TorusMean_exists_map_eq_smul
import Theorems.hex_b7.hex_b1.Thm_Formalism_FrobeniusOrbits_Decomp_restrict_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_19.Thm_GlobalTheory_IsAEOrbitSection_measure_eq
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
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
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.TorusMean
open Pointwise
variable {G V : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  (p : G →+ V) (R : V →+ G) (U : AddSubgroup G)
variable {p R U}
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace V] [BorelSpace V]
namespace GlobalTheory.Ker.TorusMean
theorem _root_.solution [LocallyCompactSpace V] [SecondCountableTopology V] [T2Space V] (hp : Continuous p)
    (hR : Continuous R) (hpR : ∀ v, p (R v) = v) (hU : IsCompact (U : Set G))
    (hO : IsOpen (tube p R U : Set G)) (μ : Measure G) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]
    (Γ : AddSubgroup G) [Countable Γ] (L : AddSubgroup V)
    (hL : ∀ v, v ∈ L ↔ ∃ γ ∈ Γ, γ ∈ tube p R U ∧ p γ = v) (hcov : ∀ w, ∃ γ ∈ Γ, γ + w ∈ tube p R U)
    (hinj : ∀ γ ∈ Γ, γ ∈ U → γ = 0) {𝓕 : Set G} (h𝓕 : IsAddFundamentalDomain Γ 𝓕 μ) (h1 : μ 𝓕 = 1)
    {Fd : Set V} (hFd : IsAddFundamentalDomain L Fd ν) {h : G → ℂ} (hc : Continuous h)
    (hΓ : ∀ γ ∈ Γ, ∀ w, h (γ + w) = h w) (hhU : ∀ u ∈ U, ∀ w, h (w + u) = h w) :
    ∫ w in 𝓕, h w ∂μ = ((ν Fd).toReal : ℂ)⁻¹ * ∫ v in Fd, h (R v) ∂ν := by
  classical
  have hpm : Measurable p := hp.measurable
  have hTm : MeasurableSet (tube p R U : Set G) := hO.measurableSet
  obtain ⟨c, hcν⟩ := exists_map_eq_smul hp hR hpR hU μ ν
  have hnull : ∀ N : Set V, ν N = 0 → μ ((tube p R U : Set G) ∩ p ⁻¹' N) = 0 := by
    intro N hN
    have hN0 : ν (toMeasurable ν N) = 0 := by rwa [measure_toMeasurable]
    apply measure_mono_null
      (Set.inter_subset_inter_right _ (Set.preimage_mono (subset_toMeasurable ν N)))
    rw [Set.inter_comm, ← Measure.restrict_apply (hpm (measurableSet_toMeasurable ν N)),
      ← Measure.map_apply hpm (measurableSet_toMeasurable ν N), hcν]
    simp [hN0]
  have hfac : ∀ w ∈ (tube p R U : Set G), h w = h (R (p w)) := by
    intro w hw
    have hu : w - R (p w) ∈ U := (mem_tube p R U w).mp hw
    have h1 := hhU _ hu (R (p w))
    rw [show R (p w) + (w - R (p w)) = w by abel] at h1
    exact h1
  have hΓT : ∀ γ ∈ Γ, γ ∈ tube p R U → p γ = 0 → γ = 0 := by
    intro γ hγ hγt h0
    apply hinj γ hγ
    have := (mem_tube p R U γ).mp hγt
    rwa [h0, map_zero, sub_zero] at this
  have hFdm : NullMeasurableSet Fd ν := hFd.nullMeasurableSet
  have hFd₀m : MeasurableSet (toMeasurable ν Fd) := measurableSet_toMeasurable ν Fd
  have hFd₀ae : toMeasurable ν Fd =ᵐ[ν] Fd := hFdm.toMeasurable_ae_eq
  have hFdsub : Fd ⊆ toMeasurable ν Fd := subset_toMeasurable ν Fd
  have hdiff : ν (toMeasurable ν Fd \ Fd) = 0 := (ae_eq_set.mp hFd₀ae).1
  have hΦ₀m : MeasurableSet ((tube p R U : Set G) ∩ p ⁻¹' toMeasurable ν Fd) := hTm.inter (hpm hFd₀m)
  have hΦae : (((tube p R U : Set G) ∩ p ⁻¹' toMeasurable ν Fd : Set G)) =ᵐ[μ]
      (((tube p R U : Set G) ∩ p ⁻¹' Fd : Set G)) := by
    rw [ae_eq_set]
    constructor
    · apply measure_mono_null _ (hnull _ hdiff)
      rintro w ⟨⟨hwT, hw0⟩, hwn⟩
      exact ⟨hwT, hw0, fun hw => hwn ⟨hwT, hw⟩⟩
    · exact measure_mono_null (fun w hw => (hw.2 ⟨hw.1.1, hFdsub hw.1.2⟩).elim) measure_empty
  have hΦ : IsAddFundamentalDomain Γ ((tube p R U : Set G) ∩ p ⁻¹' Fd) μ := by
    refine ⟨hΦ₀m.nullMeasurableSet.congr hΦae, ?_, ?_⟩
    · have hbad : ν {v | ¬ ∃ l : L, l +ᵥ v ∈ Fd} = 0 := ae_iff.mp hFd.ae_covers
      rw [ae_iff]
      refine measure_mono_null ?_ (measure_iUnion_null fun γ : Γ =>
        (show μ ((fun w => (γ : G) + w) ⁻¹'
            ((tube p R U : Set G) ∩ p ⁻¹' {v | ¬ ∃ l : L, l +ᵥ v ∈ Fd})) = 0 by
          rw [measure_preimage_add]
          exact hnull _ hbad))
      intro w hw
      simp only [Set.mem_ofPred_eq, not_exists] at hw
      obtain ⟨γ, hγ, hγw⟩ := hcov w
      refine Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, hγw, ?_⟩
      rintro ⟨l, hl⟩
      obtain ⟨γ', hγ', hγ't, hpl⟩ := (hL l).mp l.2
      apply hw ⟨γ' + γ, Γ.add_mem hγ' hγ⟩
      refine ⟨?_, ?_⟩
      · show γ' + γ + w ∈ tube p R U
        rw [add_assoc]
        exact (tube p R U).add_mem hγ't hγw
      · show p (γ' + γ + w) ∈ Fd
        rw [add_assoc, map_add, hpl]
        exact hl
    · intro γ₁ γ₂ hne
      show μ ((γ₁ +ᵥ ((tube p R U : Set G) ∩ p ⁻¹' Fd)) ∩ (γ₂ +ᵥ ((tube p R U : Set G) ∩ p ⁻¹' Fd))) = 0
      have hδΓ : (γ₁ : G) - γ₂ ∈ Γ := Γ.sub_mem γ₁.2 γ₂.2
      by_cases hδt : (γ₁ : G) - γ₂ ∈ tube p R U
      · have hl0 : p ((γ₁ : G) - γ₂) ≠ 0 := fun h0 =>
          hne (Subtype.ext (sub_eq_zero.mp (hΓT _ hδΓ hδt h0)))
        have hlL : p ((γ₁ : G) - γ₂) ∈ L := (hL _).mpr ⟨_, hδΓ, hδt, rfl⟩
        have hN : ν (Fd ∩ ((⟨p ((γ₁ : G) - γ₂), hlL⟩ : L) +ᵥ Fd)) = 0 := by
          have := hFd.aedisjoint
            (show (0 : L) ≠ ⟨p ((γ₁ : G) - γ₂), hlL⟩ from fun h => hl0 (congrArg Subtype.val h).symm)
          rw [Function.onFun, zero_vadd] at this
          exact this
        refine measure_mono_null ?_ (show μ ((fun w => -(γ₂ : G) + w) ⁻¹' ((tube p R U : Set G) ∩
            p ⁻¹' (Fd ∩ ((⟨p ((γ₁ : G) - γ₂), hlL⟩ : L) +ᵥ Fd)))) = 0 by
          rw [measure_preimage_add]
          exact hnull _ hN)
        rintro x ⟨hx1, hx2⟩
        obtain ⟨y₁, ⟨hy₁T, hy₁F⟩, rfl⟩ := hx1
        obtain ⟨y₂, ⟨hy₂T, hy₂F⟩, hxy⟩ := hx2
        have hxy' : (γ₂ : G) + y₂ = γ₁ + y₁ := hxy
        have e : (γ₁ : G) - γ₂ = y₂ - y₁ := by
          rw [sub_eq_sub_iff_add_eq_add, ← hxy']
          exact add_comm _ _
        have hy : -(γ₂ : G) + ((γ₁ : G) + y₁) = y₂ := by
          rw [← hxy', neg_add_cancel_left]
        show -(γ₂ : G) + ((γ₁ : G) + y₁) ∈ (tube p R U : Set G) ∩
          p ⁻¹' (Fd ∩ ((⟨p ((γ₁ : G) - γ₂), hlL⟩ : L) +ᵥ Fd))
        rw [hy]
        refine ⟨hy₂T, hy₂F, p y₁, hy₁F, ?_⟩
        show p ((γ₁ : G) - γ₂) + p y₁ = p y₂
        rw [← map_add, e, sub_add_cancel]
      · refine measure_mono_null ?_ measure_empty
        rintro x ⟨hx1, hx2⟩
        obtain ⟨y₁, ⟨hy₁T, -⟩, rfl⟩ := hx1
        obtain ⟨y₂, ⟨hy₂T, -⟩, hxy⟩ := hx2
        have hxy' : (γ₂ : G) + y₂ = γ₁ + y₁ := hxy
        have e : (γ₁ : G) - γ₂ = y₂ - y₁ := by
          rw [sub_eq_sub_iff_add_eq_add, ← hxy']
          exact add_comm _ _
        exact hδt (e ▸ (tube p R U).sub_mem hy₂T hy₁T)
  have hint1 : ∫ w in 𝓕, h w ∂μ = ∫ w in (tube p R U : Set G) ∩ p ⁻¹' toMeasurable ν Fd, h w ∂μ := by
    rw [h𝓕.setIntegral_eq hΦ (fun γ w => hΓ γ γ.2 w), setIntegral_congr_set hΦae.symm]
  have hint2 : ∫ w in (tube p R U : Set G) ∩ p ⁻¹' toMeasurable ν Fd, h w ∂μ =
      ∫ v in toMeasurable ν Fd, h (R v) ∂((μ.restrict (tube p R U)).map p) := by
    rw [setIntegral_map (f := fun v => h (R v)) hFd₀m
      (show Continuous (fun v => h (R v)) from hc.comp hR).aestronglyMeasurable hpm.aemeasurable,
      Measure.restrict_restrict (hpm hFd₀m), Set.inter_comm]
    apply setIntegral_congr_fun ((hpm hFd₀m).inter hTm)
    intro w hw
    exact hfac w hw.2
  have hmass : (c : ENNReal) * ν Fd = 1 := by
    have e2 : μ ((tube p R U : Set G) ∩ p ⁻¹' toMeasurable ν Fd) = (c : ENNReal) * ν Fd := by
      rw [Set.inter_comm, ← Measure.restrict_apply (hpm hFd₀m), ← Measure.map_apply hpm hFd₀m, hcν]
      simp [measure_toMeasurable]
    rw [← e2, measure_congr hΦae, hΦ.measure_eq h𝓕, h1]
  have hreal : (c : ℝ) * (ν Fd).toReal = 1 := by
    have := congrArg ENNReal.toReal hmass
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_one] at this
  rw [hint1, hint2, hcν, Measure.restrict_smul, integral_smul_nnreal_measure,
    setIntegral_congr_set hFd₀ae, NNReal.smul_def, Complex.real_smul]
  congr 1
  exact eq_inv_of_mul_eq_one_left (by exact_mod_cast hreal)
end GlobalTheory.Ker.TorusMean
