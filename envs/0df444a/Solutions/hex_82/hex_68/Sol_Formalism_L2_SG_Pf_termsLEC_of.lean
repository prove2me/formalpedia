-- Prove2me | solution 1 for Formalism.L2.SG.Pf.termsLEC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:59:40.884345+00:00
-- url     : https://prove2.me/submissions/5a8dae14-7cbb-47c0-8401-282f73a26c24

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_3d.hex_f2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FoldUnfold
import Definitions.hex_3b.hex_a0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FoldDCUnfold
import Definitions.hex_fa.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ComplexDoubleCosets_ComplexDoubleCoset
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_92.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinal
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Theorems.hex_88.hex_3f.Thm_Formalism_L2_SG_Pf_Slab_tsum_lintegral_le
import Theorems.hex_21.hex_44.Thm_Formalism_L2_SG_Pf_Slab_isSFund_fundOf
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
import Theorems.hex_4d.hex_dd.Thm_Formalism_L2_SG_Pf_ROsub_discrete
import Theorems.hex_0d.hex_63.Thm_Formalism_L2_SG_Pf_countable_of_discrete
import Theorems.hex_b8.hex_bc.Thm_Formalism_L2_SG_Pf_isFund_of_strict
import Theorems.hex_de.hex_58.Thm_Formalism_L2_SG_PoincareInHH_Cut_foldReadyX_holds
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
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
import Theorems.hex_63.hex_4c.Thm_PI_FoldDCUnfold_W_translation_exists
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
import Theorems.hex_83.hex_7e.Thm_lintegralTransversalSum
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
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
  Formalism.L2.SG.Pf.Slab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hMaj : MajPtC) (hInv : RInvC) (hCnt : CountC) : TermsLEC := by
  intro D X Y u u' Ωs hΩs hOK hOK'
  have hR : FoldReadyX X := foldReadyX_holds X
  have : SecondCountableTopology X.B.I.GA := hR.2.1
  have : BorelSpace X.B.I.GA := hR.2.2.2.1
  obtain ⟨n, n', T, T', c, hc, hM⟩ := hMaj D X Y u u'
  obtain ⟨M, hMt, hcnt⟩ := hCnt D X Y u u'
  obtain ⟨-, Ω₀, a0, hc0, h10, hT⟩ := hOK
  obtain ⟨-, Ω₀', a0', hc0', h10', hT'⟩ := hOK'
  have hPm : ∀ i, Measurable (Ph X u Y.hK (T i)) := fun i => ((hT (T i)).1 Ω₀ hc0 subset_rfl).1
  have hPm' : ∀ j, Measurable (Ph X u' Y.hK (T' j)) := fun j => ((hT' (T' j)).1 Ω₀' hc0' subset_rfl).1
  refine ⟨n, n', T, T', c * M, ENNReal.mul_ne_top hc hMt, fun Λ hΛ => ?_⟩
  set b := (Y.cs u).base Λ with hb
  have hbl : (Y.cs u).lamOf b = Λ := (Y.cs u).base_lam Λ hΛ
  have hL := ((Y.rowsOK u).1 Λ hΛ).1.1
  have := ROsub_discrete X (X.Fu u) (X.Fu u) Λ Λ hL 1
  have : Countable (NOlam X u Λ) := Formalism.L2.SG.Pf.countable_of_discrete _
  have hNset : ((NOlam X u Λ : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf) = NOcol (X.Fu u) (Y.cs u) b := by
    ext y
    show y ∈ ROset X (X.Fu u) (X.Fu u) Λ Λ 1 ↔ _
    rw [← hbl]
    constructor
    · rintro ⟨x, m, h1, h2, h3, -⟩
      exact ⟨x, m, h1, h2, h3⟩
    · rintro ⟨x, m, h1, h2, h3⟩
      exact ⟨x, m, h1, h2, h3, by simpa using h3⟩
  have hΩ := hΩs b
  rw [← hNset] at hΩ
  have hFdΩ : IsFundamentalDomain (NOlam X u Λ) (Ωs b) (Formalism.L2.SG.ProjRows.muInf X.B.I) :=
    isFund_of_strict (NOlam X u Λ) hΩ.1 hΩ.2.1 hΩ.2.2 _
  have hle : ∀ t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u'), t.lam = Λ →
      ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin ≤ NOlam X u Λ := by
    rintro t ht y ⟨x, m, h1, h2, h3, -⟩
    refine ⟨x, m, h1, h2, by rw [← ht]; exact h3, ?_⟩
    simpa [← ht] using h3
  set E : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') → Set X.B.I.Ginf := fun t =>
    if h : t.lam = Λ then Classical.choose (PI.FoldDCUnfold.W.translation_exists X.B.I.Ginf (NOlam X u Λ)
      (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin) (hle t h)) else ∅ with hE
  have hEt : ∀ t, t.lam = Λ → IsRightTransversal (NOlam X u Λ)
      (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin) (E t) := by
    intro t h
    simp only [hE, dif_pos h]
    exact Classical.choose_spec (PI.FoldDCUnfold.W.translation_exists X.B.I.Ginf (NOlam X u Λ)
      (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin) (hle t h))
  set a := aB Y u Λ with ha
  set F : Fin n → Fin n' → GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') → X.B.I.Ginf → ℝ≥0∞ :=
    fun i j t x => ‖Ph X u Y.hK (T i) (x, a)‖ₑ * ‖Ph X u' Y.hK (T' j) (t.pt⁻¹ * (x, a))‖ₑ with hF
  have hFm : ∀ i j t, Measurable (F i j t) := fun i j t =>
    ((hPm i).comp (measurable_id.prodMk measurable_const)).enorm.mul
      (((hPm' j).comp ((measurable_const_mul _).comp (measurable_id.prodMk measurable_const))).enorm)

  have hij : ∀ i j, ∑' t : {t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // t.lam = Λ},
      ∫⁻ x in FundOf t.1, F i j t.1 x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) ≤
        M * ∫⁻ y in Ωs b, ‖Ph X u Y.hK (T i) (y, a)‖ₑ *
          ∑' δ : Y.Dt u', ‖Ph X u' Y.hK (T' j) ((δ : X.B.I.GA) * (y, a))‖ₑ ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := by
    intro i j
    have hU : ∀ t : {t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // t.lam = Λ},
        ∫⁻ x in FundOf t.1, F i j t.1 x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) =
          ∫⁻ x in Ωs b, ∑' m : E t.1, F i j t.1 ((m : X.B.I.Ginf) * x) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := by
      intro t
      have hS := isSFund_fundOf Y u u' t.1
      have := ROsub_discrete X (X.Fu u) (X.Fu u') t.1.lam t.1.lam' (by rw [t.2]; exact hL) t.1.lin
      have : Countable (ROsub X (X.Fu u) (X.Fu u') t.1.lam t.1.lam' t.1.lin) :=
        Formalism.L2.SG.Pf.countable_of_discrete _
      have hFd : IsFundamentalDomain (ROsub X (X.Fu u) (X.Fu u') t.1.lam t.1.lam' t.1.lin) (FundOf t.1)
          (Formalism.L2.SG.ProjRows.muInf X.B.I) :=
        isFund_of_strict _ hS.1 hS.2.1 hS.2.2 _
      have hab : aB Y u t.1.lam = a := by rw [t.2]
      refine (lintegralTransversalSum X.B.I.Ginf (Formalism.L2.SG.ProjRows.muInf X.B.I) (NOlam X u Λ) _ (hle t.1 t.2)
        (FundOf t.1) hFd (Ωs b) hFdΩ (E t.1) (hEt t.1 t.2) (F i j t.1) (hFm i j t.1) ?_).symm
      intro s hs y
      have h := hInv D X Y u u' (T i) (T' j) t.1 s hs y
      rw [hab] at h
      exact h
    calc ∑' t : {t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // t.lam = Λ},
          ∫⁻ x in FundOf t.1, F i j t.1 x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I)
        = ∑' t : {t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // t.lam = Λ},
          ∫⁻ x in Ωs b, ∑' m : E t.1, F i j t.1 ((m : X.B.I.Ginf) * x) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) :=
          tsum_congr hU
      _ ≤ ∫⁻ x in Ωs b, ∑' t : {t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // t.lam = Λ},
            ∑' m : E t.1, F i j t.1 ((m : X.B.I.Ginf) * x) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := by
          refine tsum_lintegral_le _ fun t => ?_
          have : Countable (E t.1) := by
            have h := (hEt t.1 t.2).1
            exact Function.Injective.countable (f := fun s : E t.1 => (⟨(s : X.B.I.Ginf), h s.2⟩ : NOlam X u Λ))
              (by intro p q hpq; apply Subtype.ext; have := congrArg Subtype.val hpq; exact this)
          exact (Measurable.ennreal_tsum fun m => (hFm i j t.1).comp (measurable_const_mul _)).aemeasurable
      _ ≤ ∫⁻ x in Ωs b, M * (‖Ph X u Y.hK (T i) (x, a)‖ₑ *
            ∑' δ : Y.Dt u', ‖Ph X u' Y.hK (T' j) ((δ : X.B.I.GA) * (x, a))‖ₑ) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) :=
          lintegral_mono fun x => hcnt (T i) (T' j) Λ hΛ E hEt x
      _ = _ := lintegral_const_mul' _ _ hMt

  calc ∑' t : {t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // t.lam = Λ},
        ∫⁻ x in FundOf t.1, ‖X.Wu u x‖ₑ * ‖X.Wu u' (t.1.pt.1⁻¹ * x)‖ₑ ∂(Formalism.L2.SG.ProjRows.muInf X.B.I)
      ≤ ∑' t : {t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // t.lam = Λ},
        ∫⁻ x in FundOf t.1, c * ∑ i, ∑ j, F i j t.1 x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := by
        refine ENNReal.tsum_le_tsum fun t => lintegral_mono fun x => ?_
        have h := hM t.1 x
        have hab : aB Y u t.1.lam = a := by rw [t.2]
        rw [hab] at h
        exact h
    _ = c * ∑ i, ∑ j, ∑' t : {t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // t.lam = Λ},
        ∫⁻ x in FundOf t.1, F i j t.1 x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := by
        have hint : ∀ t : {t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // t.lam = Λ},
            ∫⁻ x in FundOf t.1, c * ∑ i, ∑ j, F i j t.1 x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) =
              c * ∑ i, ∑ j, ∫⁻ x in FundOf t.1, F i j t.1 x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := by
          intro t
          rw [lintegral_const_mul' _ _ hc, lintegral_finset_sum _ (fun i _ => Finset.measurable_sum _
            (fun j _ => hFm i j t.1))]
          congr 1
          exact Finset.sum_congr rfl fun i _ => lintegral_finset_sum _ (fun j _ => hFm i j t.1)
        rw [tsum_congr hint, ENNReal.tsum_mul_left]
        congr 1
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        exact Finset.sum_congr rfl fun i _ => Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
      _ ≤ c * ∑ i, ∑ j, M * ∫⁻ y in Ωs b, ‖Ph X u Y.hK (T i) (y, a)‖ₑ *
          ∑' δ : Y.Dt u', ‖Ph X u' Y.hK (T' j) ((δ : X.B.I.GA) * (y, a))‖ₑ ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := by
        gcongr with i _ j _
        exact hij i j
      _ = _ := by
        rw [mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; rfl
end Formalism.L2.SG.Pf
