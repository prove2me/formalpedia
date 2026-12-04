-- Prove2me | solution 1 for Formalism.L2.SG.Pf.VolPinAsm.volume_generic_odd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:35:53.064287+00:00
-- url     : https://prove2.me/submissions/648e465f-5123-4fb6-89d1-4bf3b736b855

import Mathlib
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_84.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CovolIdx
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
import Definitions.hex_af.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexFiniteNonzero
import Definitions.hex_fa.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexAStable
import Definitions.hex_ab.hex_4d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPinG
import Definitions.hex_7c.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormTransp
import Definitions.hex_58.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolPinAsm
import Theorems.hex_9a.hex_18.Thm_Formalism_L2_SG_Pf_VolPinAsm_pinned_haar
import Theorems.hex_4b.hex_c0.Thm_Formalism_L2_SG_Pf_VolPinAsm_rset_mul
import Theorems.hex_2e.hex_f8.Thm_Formalism_L2_SG_Pf_VolPinAsm_gval_of_normRep
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_9c.hex_79.Thm_Formalism_L2_SG_Pf_CovolIdx_covol_commens
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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


section
noncomputable section
open scoped Classical ENNReal
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
namespace Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
section Assembly
private theorem isHaarOnSet_conj {I : Formalism.MainNotions.S.AutInst} {S : Set I.Ginf} {μ : Measure I.Ginf}
    (h : IsHaarOnSet I S μ) (c : I.Ginf) :
    IsHaarOnSet I {y | c⁻¹ * y * c ∈ S} (μ.map (fun y => c * y * c⁻¹)) := by
  obtain ⟨hσ, h0, hS, hinv⟩ := h
  have hm : Measurable (fun y : I.Ginf => c * y * c⁻¹) := (measurable_const_mul c).mul_const c⁻¹
  let e : I.Ginf ≃ᵐ I.Ginf := (MeasurableEquiv.mulLeft c).trans (MeasurableEquiv.mulRight c⁻¹)
  have he : (fun y : I.Ginf => c * y * c⁻¹) = ⇑e := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · haveI := hσ
    rw [he]
    exact e.sigmaFinite_map
  · intro h'
    exact h0 ((Measure.map_eq_zero_iff hm.aemeasurable).mp h')
  · rw [he, e.map_apply]
    convert hS using 2
    ext y
    simp [e, mul_assoc]
  · intro s hs
    rw [Measure.map_map (measurable_const_mul s) hm]
    have hc : (fun x => s * x) ∘ (fun y : I.Ginf => c * y * c⁻¹) =
        (fun y : I.Ginf => c * y * c⁻¹) ∘ (fun x => (c⁻¹ * s * c) * x) := by
      funext y
      simp only [Function.comp]
      group
    rw [hc, ← Measure.map_map hm (measurable_const_mul _), hinv _ hs]
private theorem relIndex_map_of_injective' {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    (hf : Function.Injective f) (H K : Subgroup G) : (H.map f).relIndex (K.map f) = H.relIndex K := by
  first
  | exact Subgroup.relIndex_map_map_of_injective f hf
  | exact Subgroup.relIndex_map_map_of_injective hf
  | exact Subgroup.relIndex_map_map_of_injective H K hf
  | (rw [← Subgroup.relIndex_comap, Subgroup.comap_map_eq_self_of_injective hf])
  | exact Subgroup.relindex_map_map_of_injective f hf
private theorem H_affine_combination_eq_of_quadratic_relation (t : TT Y u u') (w : Point D.host.E (D.R.rS + 1))
    (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (L : Formalism.L2.SG.PairVal.MatR D)
    (γw s c : X.B.I.Ginf) (Φ : StG w →* X.B.I.Ginf) (hDict : DictProps t w F' L γw s c Φ)
    (μR : Measure X.B.I.Ginf) (hH : IsHaarOnSet X.B.I (Formalism.L2.SG.TermOp.Vanish.Rset t) μR)
    (KA : Set X.B.I.Ginf) (hKA : MeasurableSet KA)
    (hKAu : ∀ y, c⁻¹ * y * c ∈ Formalism.L2.SG.TermOp.Vanish.Rset t → ∃! x, x ∈
      ((Formalism.L2.SG.PairVal.stabInt D u u' Y.δ Y.M w).subgroupOf (StG w)).map Φ ∧ x * y ∈ KA)
    (hKA1 : (μR.map (fun y => c * y * c⁻¹)) KA = 1)
    (K : Set X.B.I.Ginf) (hK : MeasurableSet K)
    (hKu : ∀ r ∈ Formalism.L2.SG.TermOp.Vanish.Rset t, ∃! s, s ∈ Formalism.L2.SG.TermOp.ROinf t ∧ s * r ∈ K)
    (hAut : Formalism.L2.SG.PairVal.stabAut D u u' (X.Fu u) (Y.what₂ u) t.toTerm F' L ≤ StG w)
    (hInt : Formalism.L2.SG.PairVal.stabInt D u u' Y.δ Y.M w ≤ StG w)
    (hf1 : (Formalism.L2.SG.PairVal.stabAut D u u' (X.Fu u) (Y.what₂ u) t.toTerm F' L).relIndex
      (Formalism.L2.SG.PairVal.stabInt D u u' Y.δ Y.M w) ≠ 0)
    (hf2 : (Formalism.L2.SG.PairVal.stabInt D u u' Y.δ Y.M w).relIndex
      (Formalism.L2.SG.PairVal.stabAut D u u' (X.Fu u) (Y.what₂ u) t.toTerm F' L) ≠ 0) :
    (μR K).toReal = Formalism.L2.SG.PairVal.volIdx D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M t.toTerm w F' L := by
  classical
  set Rs := Formalism.L2.SG.TermOp.Vanish.Rset t with hRs
  set R' : Set X.B.I.Ginf := {y | c⁻¹ * y * c ∈ Rs} with hR'
  set A := ((Formalism.L2.SG.PairVal.stabInt D u u' Y.δ Y.M w).subgroupOf (StG w)).map Φ with hA
  set B := ((Formalism.L2.SG.PairVal.stabAut D u u' (X.Fu u) (Y.what₂ u) t.toTerm F' L).subgroupOf
    (StG w)).map Φ with hB
  obtain ⟨-, -, hc0, hinv⟩ := isHaarOnSet_conj hH c
  have hAsub : ∀ x ∈ A, x ∈ R' := by
    intro x hx
    obtain ⟨β, -, rfl⟩ := Subgroup.mem_map.mp hx
    exact hDict.2.1 β
  have hBsub : ∀ x ∈ B, x ∈ R' := by
    intro x hx
    obtain ⟨β, -, rfl⟩ := Subgroup.mem_map.mp hx
    exact hDict.2.1 β
  have hmulR : ∀ x ∈ R', ∀ r ∈ R', x * r ∈ R' := by
    intro x hx r hr
    have h2 := rset_mul t hx hr
    show c⁻¹ * (x * r) * c ∈ Rs
    have e : c⁻¹ * (x * r) * c = (c⁻¹ * x * c) * (c⁻¹ * r * c) := by group
    rw [e]
    exact h2
  haveI : Countable A := Set.Countable.to_subtype (s := (A : Set X.B.I.Ginf))
    (by rw [hA, Subgroup.coe_map]; exact (Set.to_countable _).image _)
  haveI : Countable B := Set.Countable.to_subtype (s := (B : Set X.B.I.Ginf))
    (by rw [hB, Subgroup.coe_map]; exact (Set.to_countable _).image _)
  set KB : Set X.B.I.Ginf := {y | c⁻¹ * y * c ∈ K} with hKBdef
  have hKB : MeasurableSet KB := hK.preimage ((measurable_const_mul c⁻¹).mul_const c)
  have hKBu : ∀ r ∈ R', ∃! x, x ∈ B ∧ x * r ∈ KB := by
    intro r hr
    obtain ⟨s0, ⟨hs0, hs0K⟩, huniq⟩ := hKu _ hr
    refine ⟨c * s0 * c⁻¹, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨β, hβ, hβe⟩ := (hDict.2.2.1 (c * s0 * c⁻¹)).mpr ⟨s0, hs0, rfl⟩
      exact Subgroup.mem_map.mpr ⟨β, Subgroup.mem_subgroupOf.mpr hβ, hβe⟩
    · show c⁻¹ * (c * s0 * c⁻¹ * r) * c ∈ K
      have e : c⁻¹ * (c * s0 * c⁻¹ * r) * c = s0 * (c⁻¹ * r * c) := by group
      rw [e]
      exact hs0K
    · rintro x ⟨hx, hxK⟩
      obtain ⟨β, hβ, rfl⟩ := Subgroup.mem_map.mp hx
      obtain ⟨r1, hr1, hr1e⟩ := (hDict.2.2.1 (Φ β)).mp ⟨β, Subgroup.mem_subgroupOf.mp hβ, rfl⟩
      have hr1s : r1 = s0 := by
        refine huniq r1 ⟨hr1, ?_⟩
        have e : r1 * (c⁻¹ * r * c) = c⁻¹ * (Φ β * r) * c := by rw [hr1e]; group
        rw [e]
        exact hxK
      rw [hr1e, hr1s]
  have hBA : B.relIndex A = (Formalism.L2.SG.PairVal.stabAut D u u' (X.Fu u) (Y.what₂ u) t.toTerm F' L).relIndex
      (Formalism.L2.SG.PairVal.stabInt D u u' Y.δ Y.M w) := by
    rw [hA, hB, relIndex_map_of_injective' Φ hDict.1, Subgroup.relIndex_subgroupOf hInt]
  have hAB : A.relIndex B = (Formalism.L2.SG.PairVal.stabInt D u u' Y.δ Y.M w).relIndex
      (Formalism.L2.SG.PairVal.stabAut D u u' (X.Fu u) (Y.what₂ u) t.toTerm F' L) := by
    rw [hA, hB, relIndex_map_of_injective' Φ hDict.1, Subgroup.relIndex_subgroupOf hAut]
  have hcomm := Formalism.L2.SG.Pf.CovolIdx.covol_commens (μR.map (fun y => c * y * c⁻¹)) R' hc0 A B
    (fun s hs => hinv s (hAsub s hs)) (fun s hs => hinv s (hBsub s hs))
    (fun s hs r hr => hmulR s (hAsub s hs) r hr) (fun s hs r hr => hmulR s (hBsub s hs) r hr)
    KA KB hKA hKB (fun r hr => hKAu r hr) hKBu (by rw [hBA]; exact hf1) (by rw [hAB]; exact hf2)
  have hνKB : (μR.map (fun y => c * y * c⁻¹)) KB = μR K := by
    rw [Measure.map_apply ((measurable_const_mul c).mul_const c⁻¹) hKB]
    congr 1
    ext y
    simp only [hKBdef, Set.mem_preimage, Set.mem_setOf_eq]
    have e : c⁻¹ * (c * y * c⁻¹) * c = y := by group
    rw [e]
  rw [hKA1, hνKB, one_mul, hBA, hAB] at hcomm
  have h2 := congrArg ENNReal.toReal hcomm
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h2
  unfold Formalism.L2.SG.PairVal.volIdx
  rw [eq_div_iff (by exact_mod_cast hf2)]
  exact h2.symm
end Assembly
end Formalism.L2.SG.Pf.VolPinAsm
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.VolPinAsm
theorem _root_.solution (hD : DictC) (hC : CovolOne3C)
    (hBin : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), PrimeHyp D u (Tu D u') →
      ∀ (t : TT Y u u') (w : Point D.host.E (D.R.rS + 1)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
        (L U : Formalism.L2.SG.PairVal.MatR D), t.relevant → t.toTerm.generic →
        Formalism.L2.SG.PairVal.NormRep t.toTerm w F' L U → Gval (lf D (X.Fu u)) F' ≠ 0 →
        (Formalism.L2.SG.PairVal.stabAut D u u' (X.Fu u) (Y.what₂ u) t.toTerm F' L : Set (Formalism.L2.SG.PairVal.GLR D)) ⊆
          Formalism.L2.SG.Pf.StabilizerIndexVolumes.StSet (ptMat w))
    (hFin : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), PrimeHyp D u (Tu D u') →
      Formalism.L2.SG.Pf.StabilizerIndexVolumes.VolumeIndexFiniteNonzero D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M) :
    Formalism.L2.SG.VolPin.VolumeOddGeneric := by
  intro D X Y u u' h3 hP t hrel hgen hG w hw μR hpin K hK hKu F' L U hN
  obtain ⟨γw, s, s', μw, hpt, hs, hs', hdec, hμw, hmap, rfl⟩ := hpin
  obtain ⟨c, Φ, hDict⟩ := hD D X Y u u' t hrel hG w hw F' L U hN γw s s' hpt hs hs' hdec
  obtain ⟨KA, hKA, hKAu, hKA1⟩ :=
    hC D X Y u u' h3 hP t hrel hG w hw F' L U hN γw s s' μw hpt hs hs' hdec hμw hmap c Φ hDict
  have hGv := gval_of_normRep t w F' L U hN hG
  have hAut : Formalism.L2.SG.PairVal.stabAut D u u' (X.Fu u) (Y.what₂ u) t.toTerm F' L ≤ StG w :=
    fun a ha => hBin D X Y u u' hP t w F' L U hrel hgen hN hGv ha
  have hInt : Formalism.L2.SG.PairVal.stabInt D u u' Y.δ Y.M w ≤ StG w := by
    unfold Formalism.L2.SG.PairVal.stabInt
    refine (Subgroup.closure_le _).mpr ?_
    intro a ha
    obtain ⟨h1, b, hb, hwb, -⟩ := ha
    show a ∈ Formalism.L2.SG.Pf.StabilizerIndexVolumes.StSet (ptMat w)
    exact ⟨h1, b, hb, hwb⟩
  obtain ⟨hf1, hf2⟩ := hFin D X Y u u' hP Y.agree t.toTerm w F' L U hrel hgen hN hGv
  exact H_affine_combination_eq_of_quadratic_relation t w F' L γw s c Φ hDict _ (pinned_haar t w γw s s' μw hs hs' hdec hμw) KA hKA hKAu hKA1
    K hK hKu hAut hInt hf1 hf2
end Formalism.L2.SG.Pf.VolPinAsm
