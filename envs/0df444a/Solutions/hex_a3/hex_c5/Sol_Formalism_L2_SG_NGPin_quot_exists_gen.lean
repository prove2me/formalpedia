-- Prove2me | solution 1 for Formalism.L2.SG.NGPin.quot_exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:05:50.437517+00:00
-- url     : https://prove2.me/submissions/7601e7e9-845a-4a67-8cb0-f7d14a396f27

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FlagExtensionRegularity
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
import Definitions.hex_01.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_WeilIndicatorMeasures_MeasurableUnitMulIndicator
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_99.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepPinExistsOfPlace
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_d0.hex_d9.Thm_Formalism_L2_SG_Pf_Weil_QuotInt_exists_fib_eq_one
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_41.hex_66.Thm_Formalism_MainNotions_BridgeLemma_LocGen_inv
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open MeasureTheory Topology NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGPin
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
namespace Formalism.L2.SG.NGPin
theorem _root_.solution (H : Subgroup G) (hH : IsClosed (H : Set G)) (μG μS : Measure G) [SigmaFinite μG]
    (hGinv : ∀ h ∈ H, μG.map (fun x => h * x) = μG) [hSsf : SigmaFinite μS] (hSne : μS ≠ 0)
    (hScon : μS (H : Set G)ᶜ = 0) (hSinv : ∀ h ∈ H, μS.map (fun x => h * x) = μS) :
    ∃ ν : Measure G, ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μG = ∫⁻ x, (∫⁻ s, f (s * x) ∂μS) ∂ν := by
  classical
  have : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  have : SigmaCompactSpace H := sigmaCompactSpace_of_locallyCompact_secondCountable
  let e : H → G := Subtype.val
  have he : MeasurableEmbedding e := hH.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hae : ∀ᵐ x ∂μS, x ∈ Set.range e := by
    rw [Subtype.range_coe, ae_iff]
    exact hScon
  set κ : Measure H := μS.comap e with hκ
  have hκmap : κ.map e = μS := by rw [hκ, he.map_comap, Measure.restrict_eq_self_of_ae_mem hae]
  haveI : SigmaFinite κ := SigmaFinite.of_map κ he.measurable.aemeasurable (by rw [hκmap]; exact hSsf)
  have hκinv : ∀ g : H, κ.map (g * ·) = κ := by
    intro g
    have hcomm : e ∘ (g * ·) = (fun x => (g : G) * x) ∘ e := by
      funext h
      rfl
    rw [← he.comap_map (κ.map (g * ·)), Measure.map_map he.measurable (measurable_const_mul g), hcomm,
      ← Measure.map_map (measurable_const_mul _) he.measurable, hκmap, hSinv _ g.2, hκ]
  haveI : κ.IsMulLeftInvariant := ⟨fun g => hκinv g⟩
  set lam : Measure H := Measure.haar with hlam
  obtain ⟨K, hKc, hK1⟩ := exists_compact_mem_nhds (1 : H)
  have hK0 : lam K ≠ 0 := (Measure.measure_pos_of_mem_nhds lam hK1).ne'
  have hKt : lam K ≠ ⊤ := hKc.measure_lt_top.ne
  have hκeq : κ = (κ K / lam K) • lam := measure_eq_div_smul κ lam hK0 hKt
  set c : ℝ≥0∞ := κ K / lam K with hc
  have hc0 : c ≠ 0 := by
    intro h0
    apply hSne
    rw [← hκmap, hκeq, h0, zero_smul, Measure.map_zero]
  have hct : c ≠ ⊤ := by
    intro ht
    have hnull : ∀ n, lam (spanningSets κ n) = 0 := fun n => by
      have h1 := measure_spanningSets_lt_top κ n
      generalize spanningSets κ n = A at h1 ⊢
      rw [hκeq, ht, Measure.smul_apply, smul_eq_mul] at h1
      by_contra hne
      rw [ENNReal.top_mul hne] at h1
      exact lt_irrefl _ h1
    have h2 : lam Set.univ = 0 := by
      rw [← iUnion_spanningSets κ]
      exact measure_iUnion_null hnull
    exact hK0 (measure_mono_null (Set.subset_univ K) h2)
  obtain ⟨β, hβm, hβ1⟩ := Formalism.L2.SG.Pf.Weil.QuotInt.exists_fib_eq_one hH lam
  set φ : G → ℝ≥0∞ := fun y => β y⁻¹ with hφ
  have hφm : Measurable φ := hβm.comp measurable_inv
  refine ⟨μG.withDensity (fun y => c⁻¹ * φ y), fun f hf => ?_⟩
  have hF2 : Measurable fun p : G × G => f (p.2 * p.1) := hf.comp (measurable_snd.mul measurable_fst)
  have hin : Measurable fun x : G => ∫⁻ s, f (s * x) ∂μS := Measurable.lintegral_prod_right' hF2
  have hfib : ∀ x : G, Measurable fun s : G => f (s * x) := fun x => hf.comp (measurable_id.mul measurable_const)
  have hsub : ∀ h : H, ∫⁻ x, c⁻¹ * φ x * f ((h : G) * x) ∂μG =
      ∫⁻ y, c⁻¹ * φ ((h : G)⁻¹ * y) * f y ∂μG := by
    intro h
    have hmap := hGinv _ h.2
    have hFm : Measurable fun y => c⁻¹ * φ ((h : G)⁻¹ * y) * f y :=
      (measurable_const.mul (hφm.comp (measurable_const_mul _))).mul hf
    calc ∫⁻ x, c⁻¹ * φ x * f ((h : G) * x) ∂μG
        = ∫⁻ x, c⁻¹ * φ ((h : G)⁻¹ * ((h : G) * x)) * f ((h : G) * x) ∂μG := by
          refine lintegral_congr fun x => ?_
          rw [inv_mul_cancel_left]
      _ = ∫⁻ y, c⁻¹ * φ ((h : G)⁻¹ * y) * f y ∂(μG.map (fun x => (h : G) * x)) :=
          (lintegral_map hFm (measurable_const_mul _)).symm
      _ = ∫⁻ y, c⁻¹ * φ ((h : G)⁻¹ * y) * f y ∂μG := by rw [hmap]
  have hone : ∀ y : G, ∫⁻ h : H, φ ((h : G)⁻¹ * y) ∂κ = c := by
    intro y
    have hval : ∀ h : H, φ ((h : G)⁻¹ * y) = β (y⁻¹ * (h : G)) := by
      intro h
      simp only [hφ, mul_inv_rev, inv_inv]
    simp_rw [hval]
    rw [hκeq, lintegral_smul_measure]
    have := hβ1 y⁻¹
    unfold Formalism.L2.SG.Pf.Weil.QuotInt.fib at this
    rw [this, smul_eq_mul, mul_one]
  symm
  have hden : Measurable fun y => c⁻¹ * φ y := measurable_const.mul hφm
  refine (lintegral_withDensity_eq_lintegral_mul μG hden hin).trans ?_
  simp only [Pi.mul_apply]
  calc ∫⁻ x, c⁻¹ * φ x * ∫⁻ s, f (s * x) ∂μS ∂μG
      = ∫⁻ x, ∫⁻ s, c⁻¹ * φ x * f (s * x) ∂μS ∂μG :=
        lintegral_congr fun x => (lintegral_const_mul _ (hfib x)).symm
    _ = ∫⁻ s, ∫⁻ x, c⁻¹ * φ x * f (s * x) ∂μG ∂μS := by
        refine lintegral_lintegral_swap ?_
        exact ((measurable_const.mul (hφm.comp measurable_fst)).mul hF2).aemeasurable
    _ = ∫⁻ h, ∫⁻ x, c⁻¹ * φ x * f ((e h) * x) ∂μG ∂κ := by
        rw [← hκmap, he.lintegral_map]
    _ = ∫⁻ h, ∫⁻ y, c⁻¹ * φ ((h : G)⁻¹ * y) * f y ∂μG ∂κ := lintegral_congr hsub
    _ = ∫⁻ y, ∫⁻ h, c⁻¹ * φ ((h : G)⁻¹ * y) * f y ∂κ ∂μG := by
        refine lintegral_lintegral_swap ?_
        have hc2 : Measurable fun p : H × G => (p.1 : G)⁻¹ * p.2 :=
          ((measurable_subtype_coe.comp measurable_fst).inv).mul measurable_snd
        exact ((measurable_const.mul (hφm.comp hc2)).mul (hf.comp measurable_snd)).aemeasurable
    _ = ∫⁻ y, f y ∂μG := by
        refine lintegral_congr fun y => ?_
        have hmeas : Measurable fun h : H => φ ((h : G)⁻¹ * y) :=
          hφm.comp ((measurable_subtype_coe.inv).mul measurable_const)
        calc ∫⁻ h, c⁻¹ * φ ((h : G)⁻¹ * y) * f y ∂κ = (∫⁻ h, c⁻¹ * φ ((h : G)⁻¹ * y) ∂κ) * f y :=
              lintegral_mul_const _ (measurable_const.mul hmeas)
          _ = (c⁻¹ * ∫⁻ h, φ ((h : G)⁻¹ * y) ∂κ) * f y := by rw [lintegral_const_mul _ hmeas]
          _ = f y := by rw [hone y, ENNReal.inv_mul_cancel hc0 hct, one_mul]
end Formalism.L2.SG.NGPin
