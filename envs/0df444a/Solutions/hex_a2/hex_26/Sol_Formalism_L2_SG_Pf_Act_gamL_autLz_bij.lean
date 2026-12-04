-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Act.gamL_autLz_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:17:28.334679+00:00
-- url     : https://prove2.me/submissions/c539c701-1a56-466e-8746-b05e96481a87

import Mathlib
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_05.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormLinks
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_95.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormClosed
import Definitions.hex_02.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActMass
import Theorems.hex_e6.hex_37.Thm_Formalism_L2_SG_Pf_Act_inclCrd_inj
import Theorems.hex_ee.hex_0e.Thm_Formalism_L2_SG_Pf_Act_indW_mk
import Theorems.hex_de.hex_d0.Thm_Formalism_L2_SG_Pf_Act_eq_of_indW
import Theorems.hex_35.hex_57.Thm_Formalism_L2_SG_Pf_Act_isoG_e
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_SG_Pf_Act_isoG_f
import Theorems.hex_cf.hex_c7.Thm_Formalism_L2_SG_Pf_Act_gf_eq
import Theorems.hex_81.hex_1e.Thm_Formalism_L2_SG_Pf_Act_lam_latOf
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
import Theorems.hex_3a.hex_c2.Thm_Formalism_L2_SG_NormCut_fmat_inv_mul
import Theorems.hex_b9.hex_a7.Thm_Formalism_L2_SG_Pf_LatDictK_dict_K
import Theorems.hex_59.hex_43.Thm_Formalism_L2_SG_Pf_LatDictK_fmatK_mul
import Theorems.hex_94.hex_25.Thm_Formalism_L2_SG_Pf_LatDict_fmat_rfinU
import Theorems.hex_57.hex_24.Thm_Formalism_L2_SG_Pf_LatDict_gW_apply
import Theorems.hex_7c.hex_5f.Thm_Formalism_L2_SG_Pf_LatDict_gW_e
import Theorems.hex_e0.hex_3d.Thm_Formalism_L2_SG_Pf_LatDict_gW_f
import Theorems.hex_9a.hex_3c.Thm_Formalism_L2_SG_Pf_LatDict_gW_gW
import Theorems.hex_32.hex_c4.Thm_Formalism_L2_SG_Pf_LatDict_gW_isom
import Theorems.hex_3e.hex_7c.Thm_Formalism_L2_SG_Pf_LatDict_gW_mem
import Theorems.hex_40.hex_9c.Thm_Formalism_L2_SG_Pf_LatDict_iotaF_ratGam
import Theorems.hex_d6.hex_bf.Thm_Formalism_L2_SG_Pf_LatDict_ratGL_UJ
import Theorems.hex_11.hex_5e.Thm_Formalism_L2_SG_Pf_LatDict_ratMat_crd
import Theorems.hex_81.hex_28.Thm_Formalism_L2_SG_Pf_LatDict_stab_Xs
import Theorems.hex_cb.hex_81.Thm_Formalism_L2_SG_Pf_LatDict_stab_perp
import Theorems.hex_e5.hex_f0.Thm_Formalism_L2_SG_Pf_LatDict_stab_symm
import Theorems.hex_4d.hex_0f.Thm_Formalism_L2_SG_Pf_LatDict_stabilizer_fix_anisotropic
import Theorems.hex_4a.hex_47.Thm_Formalism_L2_SG_Pf_LatDict_sub_prV_mem_Xs
import Theorems.hex_a1.hex_1d.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_fmat_inv_mul
import Theorems.hex_22.hex_48.Thm_Formalism_L2_SG_Pf_gmap_apply_mem
import Theorems.hex_0a.hex_8a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_inv_mul
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_3a.hex_38.Thm_PIW_AdelClassFin_DictGen_fmat_inv_mul
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_c0.hex_14.Thm_PI_TCS_Tr_eq
import Theorems.hex_07.hex_47.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_mem_gmap_iff
import Theorems.hex_f0.hex_7f.Thm_PI_WAU_B_fmat_inv_mul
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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



set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.NormCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LatDict Formalism.L2.SG.Pf.LatDictK
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u : D.what₂.Word}
variable {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (cs : ColSys X u what₂)
namespace Formalism.L2.SG.Pf.Act
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hN : Formalism.L2.SG.PoincareInHH.Cut.NeatKu X u hK) (q : {Λ // Λ ∈ what₂}) :
    Function.Bijective (gamL_autLz cs q) := by
  have hXs : (X.Fu u).X = Xs X := by
    show Submodule.span D.host.E (Set.range (X.Fu u).e) = _
    rw [X.Fu_e u]; rfl
  constructor
  · rintro ⟨g1, hg1⟩ ⟨g2, hg2⟩ heq
    have hf : (indW (isoG g1) (isoG_stab g1) : WbQ D (X.Fu u) → WbQ D (X.Fu u)) =
        indW (isoG g2) (isoG_stab g2) := congrArg Subtype.val heq
    have hi := eq_of_indW (isoG_stab g1) (isoG_stab g2) (isoG_e g1) (isoG_e g2) (isoG_f g1) (isoG_f g2)
      (LinearMap.coe_injective hf)
    have h2 : (g1 : X.B.I.GA).2 = (g2 : X.B.I.GA).2 := gf_eq fun y => by
      rw [← isoG_spec, ← isoG_spec, hi]
    have h0 : g1⁻¹ * g2 = 1 := by
      refine hN 1 (g1⁻¹ * g2) ?_
      have e : (1 : Hfin X u)⁻¹ * iotaF X u (g1⁻¹ * g2) * 1 = 1 := by
        have : iotaF X u g1 = iotaF X u g2 := Subtype.ext h2
        simp only [inv_one, one_mul, mul_one, map_mul, map_inv, this, inv_mul_cancel]
      rw [e]; exact (Ku X u hK).one_mem
    rw [inv_mul_eq_one] at h0
    subst h0
    rfl
  · rintro ⟨φ, γ0, hγ0, hγ0Λ, hφ⟩
    set hb := cs.h (cs.base q.1) with hhb
    have hγ0' := stab_symm X u hγ0
    have h1 : gW X γ0 ∘ₗ gW X γ0.symm = LinearMap.id :=
      LinearMap.ext fun y => gW_gW X u hγ0 hγ0' (fun w => γ0.apply_symm_apply w) y
    have h2 : gW X γ0.symm ∘ₗ gW X γ0 = LinearMap.id :=
      LinearMap.ext fun y => gW_gW X u hγ0' hγ0 (fun w => γ0.symm_apply_apply w) y
    have hM := ratGL_UJ X (gW X γ0) (gW X γ0.symm) h1 h2 (gW_isom X u hγ0)
    have hfix : ∀ y ∈ fixSet X u, ((ratGL X (gW X γ0) (gW X γ0.symm) h1 h2 : GL (Fin X.B.I.n) X.B.I.E) :
        Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ y = y := by
      rintro y ((⟨a, rfl⟩ | ⟨a, rfl⟩) | hy)
      · show ratMat X (gW X γ0) *ᵥ X.crd (X.eX a) = X.crd (X.eX a)
        rw [ratMat_crd, gW_e]
      · show ratMat X (gW X γ0) *ᵥ X.crd (X.fY a) = X.crd (X.fY a)
        rw [ratMat_crd, gW_f]
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        show ratMat X (gW X γ0) *ᵥ X.crd (X.zu u) = X.crd (X.zu u)
        rw [ratMat_crd, stabilizer_fix_anisotropic X u hγ0]
    set c := ratGam X u _ hM hfix with hc
    have hspec : ∀ y, X.B.I.fmat (rfinU X _ hM) *ᵥ incl X.B.I (X.crd y) = incl X.B.I (X.crd (gW X γ0 y)) := by
      intro y
      rw [fmat_rfinU]
      have h4 : incl X.B.I (ratMat X (gW X γ0) *ᵥ X.crd y) =
          (ratMat X (gW X γ0)).map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) *ᵥ incl X.B.I (X.crd y) := by
        funext i
        exact RingHom.map_mulVec (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) (ratMat X (gW X γ0)) (X.crd y) i
      show (ratMat X (gW X γ0)).map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) *ᵥ incl X.B.I (X.crd y) = _
      rw [← h4, ratMat_crd]
    have e2 : ∀ y, X.B.I.fmat (rfinU X _ hM)⁻¹ *ᵥ incl X.B.I (X.crd y) = incl X.B.I (X.crd (gW X γ0.symm y)) := by
      intro y
      have h3 := hspec (gW X γ0.symm y)
      rw [gW_gW X u hγ0 hγ0' (fun w => γ0.apply_symm_apply w) y] at h3
      rw [← h3, mulVec_mulVec, unitaryCongruence.fmat_inv_mul X.B.I, one_mulVec]
    have hlat := lam_latOf cs q
    have hmap : ∀ y ∈ latOf X u hb, γ0 y ∈ latOf X u hb := by
      intro y hy
      rw [← hlat] at hy ⊢
      rw [← hγ0Λ]
      exact (gmap_apply_mem γ0 _ y).2 hy
    have hmap' : ∀ y ∈ latOf X u hb, γ0.symm y ∈ latOf X u hb := by
      intro y hy
      rw [← hlat] at hy ⊢
      have : y ∈ Formalism.HermitianLatticesTheory.gmap γ0 q.1 := by rw [hγ0Λ]; exact hy
      rwa [Formalism.L2.SG.Saturated.mem_gmap_iff] at this
    have hgW : ∀ y, gW X γ0.symm y ∈ q.1 ↔ y ∈ q.1 := by
      intro y
      rw [← SetLike.mem_coe, ← SetLike.mem_coe, hlat]
      constructor
      · intro hy
        have := gW_mem X u hb hb hmap hy
        rwa [gW_gW X u hγ0 hγ0' (fun w => γ0.apply_symm_apply w) y] at this
      · intro hy; exact gW_mem X u hb hb hmap' hy
    have hK0 : colD hb (iotaF X u c * hb) ∈ X.B.I.Kset := by
      have hd := dict_K X ((hb : X.B.I.Gf) * X.xu u) (((iotaF X u c * hb : Hfin X u) : X.B.I.Gf) * X.xu u)
        (q.1 : Set (VS D).V) (fun y => lam_iff cs q y) (fun y => by
          have e : (((iotaF X u c * hb : Hfin X u) : X.B.I.Gf) * X.xu u)⁻¹ =
              ((hb : X.B.I.Gf) * X.xu u)⁻¹ * (rfinU X _ hM)⁻¹ := by
            rw [Subgroup.coe_mul, hc, iotaF_ratGam]; group
          show y ∈ q.1 ↔ _
          rw [e, fmatK_mul, ← mulVec_mulVec, e2, ← lam_iff cs q]
          exact (hgW y).symm)
      exact hd
    refine ⟨⟨c, hK0⟩, Subtype.ext ?_⟩
    have hiso : ∀ y, isoG c y = gW X γ0 y := fun y => by
      apply inclCrd_inj
      rw [isoG_spec]
      exact hspec y
    funext w
    induction w using Submodule.Quotient.induction_on with
    | H x =>
      show indW (isoG c) (isoG_stab c) (Submodule.Quotient.mk x) = φ (Submodule.Quotient.mk x)
      rw [indW_mk, hφ x (stab_perpS hγ0 x.2), Submodule.Quotient.eq]
      show isoG c x.1 - γ0 x.1 ∈ (X.Fu u).X
      rw [hiso]
      refine hXs.ge ?_
      rw [gW_apply]
      have hx : ∀ a, (VS D).hT (X.eX a) x.1 = 0 := fun a =>
        x.2 _ (by rw [hXs]; exact eX_mem_Xs X a)
      have hA := sub_prV_mem_Xs X hx
      have hB := stab_Xs X u hγ0 hA
      have hC := stab_perp X u hγ0 x.1
      have e : x.1 - prV X x.1 + prV X (γ0 (prV X x.1)) - γ0 x.1 =
          (x.1 - prV X x.1) - γ0 (x.1 - prV X x.1) - (γ0 (prV X x.1) - prV X (γ0 (prV X x.1))) := by
        rw [map_sub]; abel
      rw [e]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ hA hB) hC
end Formalism.L2.SG.Pf.Act
