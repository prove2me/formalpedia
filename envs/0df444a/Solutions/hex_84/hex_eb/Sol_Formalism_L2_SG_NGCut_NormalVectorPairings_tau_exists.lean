-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.tau_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:49:15.376868+00:00
-- url     : https://prove2.me/submissions/3b799f03-0b3a-4e17-a08c-2afac3ec3c83

import Mathlib
import Definitions.hex_87.hex_a6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FvecMemAsp
import Definitions.hex_6c.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TauExists
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e6.hex_96.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_IsUT_flip
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_87.hex_52.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_Asp_inf_Hsp
import Theorems.hex_42.hex_54.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_Asp_symm
import Theorems.hex_e9.hex_50.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_Gflag_swap
import Theorems.hex_9e.hex_b6.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_X_le_Asp
import Theorems.hex_31.hex_d7.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_omp_e
import Theorems.hex_62.hex_1f.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_omp_omp
import Theorems.hex_e0.hex_1b.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_swap
import Theorems.hex_0d.hex_e2.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_finrank_Hsp
import Theorems.hex_e0.hex_f8.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_fvec_mem_Asp
import Theorems.hex_64.hex_18.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_hT_A_H
import Theorems.hex_ad.hex_9a.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_hT_H_A
import Theorems.hex_8d.hex_63.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_hT_X_X
import Theorems.hex_3d.hex_4b.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_hT_z_X
import Theorems.hex_ca.hex_e2.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_isCompl_AH
import Theorems.hex_79.hex_e3.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_line
import Theorems.hex_18.hex_3d.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_pairing_omegaPrime_z
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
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
import Theorems.hex_97.hex_36.Thm_P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_fvec__mem_Asp_89c69aeeaecd
import Theorems.hex_0e.hex_8b.Thm_PI_FRS_hT_X_X
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Module Matrix
open Formalism.MainNotions.S Formalism.BasicNotions
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
private theorem sub_mem_X_of_mem_Asp_of_hT_orth {F : FlagG S r T} {F' : FlagG S r T'} (hG : Gflag F F' ≠ 0) (hT : T ≠ 0)
    (hTs : star T = T) (σ : S.V →ₗ[E] S.V) (hσf : ∀ x ∈ F.X, σ x - x ∈ F.X) (hσz : σ F.z - F.z ∈ F.X)
    (hσω : σ (omp F F') - omp F F' ∈ F.X) {a : S.V} (ha : a ∈ Asp F F')
    (hX : ∀ x ∈ F.X, S.hT x a = 0) : σ a - a ∈ F.X := by
  classical
  have hz : F.z ∈ Asp F F' := by
    simpa [FlagG.fvec, Fin.snoc_last] using fvec_mem_Asp F F' (Fin.last r)
  have hom : omp F F' ∈ Asp F F' := by
    unfold omp
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (fvec'_mem_Asp F F' b)
  have homX : ∀ x ∈ F.X, S.hT x (omp F F') = 0 := by
    intro x hx
    have hle : F.X ≤ LinearMap.ker (S.hT.flip (omp F F')) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      simpa [brS] using brS_omp_e F F' i
    simpa using hle hx
  have hzX : ∀ x ∈ F.X, S.hT x F.z = 0 := by
    intro x hx
    have h := brS_swap (S := S) x F.z
    simp only [brS] at h
    rw [h, hT_z_X F hx, star_zero]
  have hzz : S.hT F.z F.z = -T := F.z_norm
  have hzo : S.hT F.z (omp F F') = Dl F F' (r + 1) := by simpa [brS] using pairing_omegaPrime_z F F'
  have hoz : S.hT (omp F F') F.z = star (Dl F F' (r + 1)) := by
    have h := brS_swap (S := S) (omp F F') F.z
    simp only [brS] at h
    rw [h, hzo]
  have hoo : S.hT (omp F F') (omp F F') = -T' * (Dl F F' r * star (Dl F F' r)) := by
    simpa [brS] using brS_omp_omp F F'
  obtain ⟨y0, hy0⟩ : ∃ y0 : S.V, y0 = T • omp F F' + Dl F F' (r + 1) • F.z := ⟨_, rfl⟩
  have hy0A : y0 ∈ Asp F F' := by
    rw [hy0]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hom) (Submodule.smul_mem _ _ hz)
  have hXy0 : ∀ x ∈ F.X, S.hT x y0 = 0 := by
    intro x hx
    rw [hy0]
    simp [homX x hx, hzX x hx]
  have hzy0 : S.hT F.z y0 = 0 := by
    rw [hy0]
    simp only [map_add, map_smul, smul_eq_mul, hzo, hzz]
    ring
  have hy0z : S.hT y0 F.z = 0 := by
    rw [hy0]
    simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      starRingEnd_apply, hoz, hzz, hTs]
    ring
  have hy0o : S.hT y0 (omp F F') = T * (-T' * (Dl F F' r * star (Dl F F' r))) + star (Dl F F' (r + 1)) * Dl F F' (r + 1) := by
    rw [hy0]
    simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      starRingEnd_apply, hoo, hzo, hTs]
  have hy0y0 : S.hT y0 y0 = T * Gflag F F' := by
    have e : S.hT y0 y0 = T * S.hT y0 (omp F F') + Dl F F' (r + 1) * S.hT y0 F.z := by
      conv_lhs => rw [show S.hT y0 y0 = S.hT y0 (T • omp F F' + Dl F F' (r + 1) • F.z) by rw [← hy0]]
      simp only [map_add, map_smul, smul_eq_mul]
    rw [e, hy0o, hy0z]
    simp only [Gflag]
    ring
  have hy0ne : S.hT y0 y0 ≠ 0 := by
    rw [hy0y0]
    exact mul_ne_zero hT hG
  have horth : ∀ u : S.V, (∀ x ∈ F.X, S.hT x u = 0) → S.hT F.z u = 0 → u ∈ Asp F F' →
      u ∈ Qsp F (Hsp F F') := by
    intro u h1 h2 h3
    have hle : F.X ⊔ E ∙ F.z ⊔ Hsp F F' ≤ LinearMap.ker (S.hT.flip u) := by
      refine sup_le (sup_le ?_ ?_) ?_
      · intro x hx
        simpa using h1 x hx
      · rw [Submodule.span_singleton_le_iff_mem]
        simpa using h2
      · intro x hx
        simpa using hT_H_A h3 hx
    simp only [Qsp, Lat.orth, Submodule.mem_iInf, LinearMap.mem_ker]
    intro x hx
    simpa using hle hx
  obtain ⟨v, hv⟩ : ∃ v : S.V, v = a - (-(S.hT F.z a) / T) • F.z - (S.hT y0 a / (T * Gflag F F')) • y0 :=
    ⟨_, rfl⟩
  have hvA : v ∈ Asp F F' := by
    rw [hv]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ ha (Submodule.smul_mem _ _ hz))
      (Submodule.smul_mem _ _ hy0A)
  have hvXo : ∀ x ∈ F.X, S.hT x v = 0 := by
    intro x hx
    rw [hv]
    simp [hX x hx, hzX x hx, hXy0 x hx]
  have hzv : S.hT F.z v = 0 := by
    rw [hv]
    simp only [map_sub, map_smul, smul_eq_mul, hzz, hzy0]
    field_simp
    ring
  have hy0v : S.hT y0 v = 0 := by
    rw [hv]
    simp only [map_sub, map_smul, smul_eq_mul, hy0z, hy0y0]
    field_simp
    ring
  have hy0Q : y0 ∈ Qsp F (Hsp F F') := horth y0 hXy0 hzy0 hy0A
  have hvQ : v ∈ Qsp F (Hsp F F') := horth v hvXo hzv hvA
  have hvX : v ∈ F.X := line F hT (Hsp F F') (fun x hx h hh => hT_A_H (X_le_Asp F F' hx) hh)
      (fun h hh => hT_A_H hz hh)
      (fun x hx hxH => by
        have hm : x ∈ Asp F F' ⊓ Hsp F F' := ⟨X_le_Asp F F' hx, hxH⟩
        rwa [Asp_inf_Hsp F F' hG, Submodule.mem_bot] at hm)
      (by have := finrank_Hsp F F' hG; omega)
      hy0Q (by simpa [brS] using hy0ne) hvQ (by simpa [brS] using hy0v)
  have hW : ∀ u, u ∈ F.X.comap (σ - LinearMap.id) ↔ σ u - u ∈ F.X := fun u => by simp
  have hy0W : σ y0 - y0 ∈ F.X := by
    have e : σ y0 - y0 = T • (σ (omp F F') - omp F F') + Dl F F' (r + 1) • (σ F.z - F.z) := by
      rw [hy0]
      simp only [map_add, map_smul, smul_sub]
      abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hσω) (Submodule.smul_mem _ _ hσz)
  have hav : a = v + (-(S.hT F.z a) / T) • F.z + (S.hT y0 a / (T * Gflag F F')) • y0 := by
    rw [hv]
    abel
  rw [← hW, hav]
  exact Submodule.add_mem _ (Submodule.add_mem _ ((hW v).2 (hσf v hvX))
    (Submodule.smul_mem _ _ ((hW _).2 hσz))) (Submodule.smul_mem _ _ ((hW _).2 hy0W))
end Formalism.L2.SG.NGCut.NormalVectorPairings
end
end

set_option autoImplicit false
noncomputable section
open Module Matrix
open Formalism.MainNotions.S Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution (F : FlagG S r T) (F1 : FlagG S r T') (hG : Gflag F F1 ≠ 0) (hT : T ≠ 0) (hTs : star T = T)
    (hT' : T' ≠ 0) (hTs' : star T' = T') (σ ς : S.V ≃ₗ[E] S.V) (hσi : σ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (hσf : ∀ x ∈ F.X, σ x - x ∈ F.X) (hσX : ∀ x ∈ F.X, σ.symm x ∈ F.X) (hσz : σ F.z - F.z ∈ F.X)
    (hςf : ∀ x ∈ F1.X, ς x - x ∈ F1.X) (hςz : ς F1.z - F1.z ∈ F1.X)
    (hσω : σ (omp F F1) - omp F F1 ∈ F.X) (hςω : ς (omp F1 F) - omp F1 F ∈ F1.X)
    (h3 : ∀ w ∈ Hsp F F1, ∃ w0 ∈ Hsp F F1, σ w - w0 ∈ F.X ∧ ς w - w0 ∈ F1.X) :
    ∃ τ : S.V ≃ₗ[E] S.V, τ ∈ Formalism.HermitianLatticesTheory.isom S.hT ∧ (∀ a ∈ Asp F F1, τ a = a) ∧
      (∀ y ∈ Lat.orth S F.X, τ y - σ y ∈ F.X) ∧ (∀ y ∈ Lat.orth S F1.X, τ y - ς y ∈ F1.X) := by
  classical
  have hc := isCompl_AH F F1 hG
  have hσ : ∀ x y, S.hT (σ x) (σ y) = S.hT x y := hσi
  choose p hpH hpσ hpς using fun w : Hsp F F1 => h3 w.1 w.2
  have huniq : ∀ (w : Hsp F F1) (u : S.V), u ∈ Hsp F F1 → σ w - u ∈ F.X → p w = u := by
    intro w u hu hσu
    have hd : p w - u ∈ Asp F F1 ⊓ Hsp F F1 := by
      refine ⟨X_le_Asp F F1 ?_, Submodule.sub_mem _ (hpH w) hu⟩
      have h := Submodule.sub_mem _ hσu (hpσ w)
      rwa [sub_sub_sub_cancel_left] at h
    rw [Asp_inf_Hsp F F1 hG, Submodule.mem_bot] at hd
    exact sub_eq_zero.mp hd
  let Pl : Hsp F F1 →ₗ[E] S.V :=
    { toFun := p
      map_add' := fun w1 w2 => huniq (w1 + w2) (p w1 + p w2) (Submodule.add_mem _ (hpH w1) (hpH w2)) (by
        have h := Submodule.add_mem _ (hpσ w1) (hpσ w2)
        rw [Submodule.coe_add, map_add]
        convert h using 1
        abel)
      map_smul' := fun c w => huniq (c • w) (c • p w) (Submodule.smul_mem _ c (hpH w)) (by
        have h := Submodule.smul_mem _ c (hpσ w)
        rw [Submodule.coe_smul, map_smul]
        convert h using 1
        rw [smul_sub]) }
  have hp0 : p 0 = 0 := map_zero Pl
  let τl : S.V →ₗ[E] S.V := (Asp F F1).subtype ∘ₗ (Asp F F1).projectionOnto (Hsp F F1) hc +
    Pl ∘ₗ (Hsp F F1).projectionOnto (Asp F F1) hc.symm
  have hsplit : ∀ y, ∃ a ∈ Asp F F1, ∃ w : Hsp F F1, y = a + w ∧ τl y = a + p w := fun y =>
    ⟨_, Submodule.projection_apply_mem hc y, (Hsp F F1).projectionOnto (Asp F F1) hc.symm y,
      (Submodule.projection_add_projection_eq_self hc y).symm, rfl⟩
  have hσXH : ∀ x ∈ F.X, ∀ w : Hsp F F1, S.hT (σ w) x = 0 ∧ S.hT x (σ w) = 0 := by
    intro x hx w
    have hx' : σ.symm x ∈ Asp F F1 := X_le_Asp F F1 (hσX x hx)
    have e : x = σ (σ.symm x) := (σ.apply_symm_apply x).symm
    constructor
    · rw [e, hσ]
      exact hT_H_A hx' w.2
    · rw [e, hσ]
      exact hT_A_H hx' w.2
  have hpp : ∀ w w' : Hsp F F1, S.hT (p w) (p w') = S.hT (w : S.V) w' := by
    intro w w'
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ F.X, p w = σ w - x := ⟨σ w - p w, hpσ w, by abel⟩
    obtain ⟨x', hx', hxe'⟩ : ∃ x' ∈ F.X, p w' = σ w' - x' := ⟨σ w' - p w', hpσ w', by abel⟩
    rw [hxe, hxe']
    simp only [map_sub, LinearMap.sub_apply, hσ, (hσXH x hx w').2, (hσXH x' hx' w).1,
      hT_X_X F hx hx', sub_zero]
  have hiso : ∀ x y, S.hT (τl x) (τl y) = S.hT x y := by
    intro x y
    obtain ⟨a, ha, w, hx, hτx⟩ := hsplit x
    obtain ⟨a', ha', w', hy, hτy⟩ := hsplit y
    rw [hτx, hτy, hx, hy]
    simp only [map_add, LinearMap.add_apply, hT_A_H ha (hpH w'), hT_H_A ha' (hpH w),
      hT_A_H ha w'.2, hT_H_A ha' w.2, hpp, add_zero, zero_add]
  have hinj : Function.Injective τl := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine S.nondeg.1 x fun y => ?_
    rw [← hiso x y, hx, map_zero, LinearMap.zero_apply]
  refine ⟨LinearEquiv.ofInjectiveEndo τl hinj, ?_, ?_, ?_, ?_⟩
  · show ∀ x y, S.hT (LinearEquiv.ofInjectiveEndo τl hinj x) (LinearEquiv.ofInjectiveEndo τl hinj y) =
      S.hT x y
    intro x y
    simp only [LinearEquiv.coe_ofInjectiveEndo]
    exact hiso x y
  · intro a ha
    simp only [LinearEquiv.coe_ofInjectiveEndo]
    obtain ⟨a', ha', w, hs, hτa⟩ := hsplit a
    have hw0 : (w : S.V) = 0 := by
      have hwA : (w : S.V) ∈ Asp F F1 := by
        have e : (w : S.V) = a - a' := by rw [hs]; abel
        rw [e]
        exact Submodule.sub_mem _ ha ha'
      have hm : (w : S.V) ∈ Asp F F1 ⊓ Hsp F F1 := ⟨hwA, w.2⟩
      rwa [Asp_inf_Hsp F F1 hG, Submodule.mem_bot] at hm
    have hw : w = 0 := Subtype.ext hw0
    rw [hτa, hw, hp0, add_zero]
    rw [hs, hw0, add_zero]
  · intro y hy
    have hyo : ∀ x ∈ F.X, S.hT x y = 0 := by
      simpa [Lat.orth, Submodule.mem_iInf] using hy
    simp only [LinearEquiv.coe_ofInjectiveEndo]
    obtain ⟨a, ha, w, hs, hτy⟩ := hsplit y
    have hX : ∀ x ∈ F.X, S.hT x a = 0 := by
      intro x hx
      have e : a = y - w := by rw [hs]; abel
      rw [e, map_sub, hyo x hx, hT_A_H (X_le_Asp F F1 hx) w.2, sub_zero]
    have key := sub_mem_X_of_mem_Asp_of_hT_orth hG hT hTs σ.toLinearMap hσf hσz hσω ha hX
    rw [hτy, hs, map_add]
    have e : a + p w - (σ a + σ w) = -(σ.toLinearMap a - a) - (σ w - p w) := by
      simp only [LinearEquiv.coe_coe]
      abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ key) (hpσ w)
  · intro y hy
    have hyo : ∀ x ∈ F1.X, S.hT x y = 0 := by
      simpa [Lat.orth, Submodule.mem_iInf] using hy
    simp only [LinearEquiv.coe_ofInjectiveEndo]
    obtain ⟨a, ha, w, hs, hτy⟩ := hsplit y
    have hX : ∀ x ∈ F1.X, S.hT x a = 0 := by
      intro x hx
      have hxA : x ∈ Asp F F1 := by
        rw [← Asp_symm F F1]
        exact X_le_Asp F1 F hx
      have e : a = y - w := by rw [hs]; abel
      rw [e, map_sub, hyo x hx, hT_A_H hxA w.2, sub_zero]
    have hG' : Gflag F1 F ≠ 0 := by rw [Gflag_swap]; exact hG
    have ha' : a ∈ Asp F1 F := by rw [Asp_symm]; exact ha
    have key := sub_mem_X_of_mem_Asp_of_hT_orth hG' hT' hTs' ς.toLinearMap hςf hςz hςω ha' hX
    rw [hτy, hs, map_add]
    have e : a + p w - (ς a + ς w) = -(ς.toLinearMap a - a) - (ς w - p w) := by
      simp only [LinearEquiv.coe_coe]
      abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ key) (hpς w)
end Formalism.L2.SG.NGCut.NormalVectorPairings
