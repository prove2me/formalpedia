-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq.uniqC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:46:03.932731+00:00
-- url     : https://prove2.me/submissions/3d643f1d-6a73-4641-b383-31d11b32433e

import Definitions.hex_d1.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnipotentFrameFixers
import Definitions.hex_3b.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarUniq
import Theorems.hex_24.hex_c4.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_detGa__b442a8d70744
import Theorems.hex_2b.hex_6b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_gz_atMat
import Theorems.hex_0c.hex_5b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_rigid
import Theorems.hex_3d.hex_87.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_fix_X
import Theorems.hex_79.hex_09.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_perp_iso
import Theorems.hex_33.hex_d5.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_fix_fvec
import Theorems.hex_c3.hex_51.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_moves_fvec
import Theorems.hex_bc.hex_40.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_mem_unipotent_fixer_of
import Theorems.hex_3b.hex_fd.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_unipotent_lattice_fixer_props
import Theorems.hex_6a.hex_da.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_unipotent_frame_fixer_props
import Theorems.hex_65.hex_16.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_nilradical_relation_refl
import Theorems.hex_20.hex_05.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_lattice_flag_relation_symm
import Theorems.hex_0e.hex_ac.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_lattice_flag_relation_trans
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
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
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_9c.hex_ad.Thm_Formalism_L2_SG_CntLocal_ga_gram
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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



set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.AtPt Matrix Polynomial
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (u u' F0 what₂)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq
theorem _root_.solution : UniqC Zd u u' F0 what₂ := by
  intro γ Z hCtx F'₂ φ φ' hS F' F'' Λ₂ Λ₃ hP' hP'' hR2 hR3
  obtain ⟨n, hn, hmn, hnΛ⟩ := hR2
  obtain ⟨m, hm, hmm, hmΛ⟩ := hR3
  obtain ⟨hiso_n, hperp_n, he_n, hz_n⟩ := unipotent_frame_fixer_props hn
  obtain ⟨hiso_m, hperp_m, he_m, hz_m⟩ := unipotent_frame_fixer_props hm
  constructor
  ·
    intro hΛ
    subst hΛ
    set k := n.symm.trans m
    have hk : k ∈ N0 F0 γ.lam := by
      refine mem_unipotent_fixer_of (fun x y => ?_) ?_ (fun w hw => ?_) (fun a => ?_) ?_
      · simp only [k, LinearEquiv.trans_apply, hiso_m]
        rw [← hiso_n, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      · have h1 : (n.symm : (VS D).V → (VS D).V) '' γ.lam = Λ₂ := by
          rw [← hnΛ, Set.image_image]; simp
        rw [show ⇑k = ⇑m ∘ ⇑n.symm from rfl, Set.image_comp, h1, hmΛ]
      · have hy : ∀ x ∈ F0.X, (VS D).hT x (n.symm w) = 0 := fun x hx => by
          rw [← hiso_n, fix_X F0 he_n x hx, LinearEquiv.apply_symm_apply]; exact hw x hx
        have h1 := hperp_m _ hy
        have h2 := hperp_n _ hy
        rw [LinearEquiv.apply_symm_apply] at h2
        have := Submodule.sub_mem _ h1 h2
        simp only [k, LinearEquiv.trans_apply]
        rwa [sub_sub_sub_cancel_right] at this
      · simp only [k, LinearEquiv.trans_apply]
        rw [(LinearEquiv.symm_apply_eq _).2 (he_n a).symm, he_m]
      · simp only [k, LinearEquiv.trans_apply]
        rw [(LinearEquiv.symm_apply_eq _).2 hz_n.symm, hz_m]
    have hrel : NilradicalFlagMoved F0 γ.lam F' F'' := by
      refine ⟨k, hk, fun a => ?_, ?_⟩
      · simp only [k, LinearEquiv.trans_apply]
        rw [(LinearEquiv.symm_apply_eq _).2 (hmn.1 a).symm, hmm.1 a]
      · simp only [k, LinearEquiv.trans_apply]
        rw [(LinearEquiv.symm_apply_eq _).2 hmn.2.symm, hmm.2]
    ext F'''
    simp only [cls, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hE, hr⟩; exact ⟨hE, lattice_flag_relation_trans (lattice_flag_relation_symm hrel) hr⟩
    · rintro ⟨hE, hr⟩; exact ⟨hE, lattice_flag_relation_trans hrel hr⟩
  ·
    intro hcls
    have hmem : F'' ∈ cls γ Z F'' := ⟨hP''.1, nilradical_relation_refl γ.lam F''⟩
    rw [← hcls] at hmem
    obtain ⟨-, k, hk, hke, hkz⟩ := hmem
    obtain ⟨hiso_k, hΛk, hperp_k, he_k, hz_k⟩ := unipotent_lattice_fixer_props hk

    obtain ⟨w, -, w', hG', -, hZ⟩ := hCtx
    set v : Fin (D.R.rS + 1) ⊕ Fin (D.R.rS + 1) → (VS D).V := Sum.elim F0.fvec F'₂.fl.fvec
    have hGa : (Matrix.of fun j i => (VS D).hT (v j) (v i)) =
        Ga (CntLocal.Tn u) ((Tu D u' : ℕ) : D.host.E) (Formalism.MainNotions.S.Zhat F0 F'₂.fl) := by
      ext j i
      rw [ga_gram]
      rfl
    have hGZ : GZ (CntLocal.Tn u) ((Tu D u' : ℕ) : D.host.E) Z ≠ 0 := by
      have := gz_atMat hZ (D.mem u).A.T (D.mem u').A.T
      intro h0
      apply hG'
      rw [← this]
      exact h0
    have hM : (Matrix.of fun j i => (VS D).hT (v j) (v i)).det ≠ 0 := by
      rw [hGa, detGa']
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
      have hZ' : Formalism.MainNotions.S.Zhat F0 F'₂.fl = Z := hS.1
      rw [hZ']
      exact hGZ
    have hX : F0.X ≤ Submodule.span D.host.E (Set.range v) := by
      apply Submodule.span_mono
      rintro _ ⟨a, rfl⟩
      refine ⟨Sum.inl a.castSucc, ?_⟩
      simp [v, FlagG.fvec]
    have heq : n.trans k = m := by
      refine rigid v hM F0.X hX (n.trans k) m (fun x y => ?_) hiso_m (fun w hw => ?_) hperp_m
        (fun x hx => ?_) (fun j => ?_)
      · simp only [LinearEquiv.trans_apply, hiso_k, hiso_n]
      · simp only [LinearEquiv.trans_apply]
        have h1 := hperp_k (n w) (perp_iso F0 hiso_n (fix_X F0 he_n) w hw)
        have h2 := hperp_n w hw
        have := Submodule.add_mem _ h1 h2
        rwa [sub_add_sub_cancel] at this
      · simp only [LinearEquiv.trans_apply, fix_X F0 he_n x hx, fix_X F0 he_k x hx]
      · rcases j with i | i
        · simp only [v, Sum.elim_inl, LinearEquiv.trans_apply, fix_fvec F0 he_n hz_n, fix_fvec F0 he_k hz_k,
            fix_fvec F0 he_m hz_m]
        · simp only [v, Sum.elim_inr, LinearEquiv.trans_apply, moves_fvec hmn, moves_fvec hmm]
          exact moves_fvec (n := k) ⟨hke, hkz⟩ i
    have h2 : (m : (VS D).V → (VS D).V) '' Λ₂ = γ.lam := by
      rw [← heq, show ⇑(n.trans k) = ⇑k ∘ ⇑n from rfl, Set.image_comp, hnΛ, hΛk]
    apply SetLike.coe_injective
    exact Set.image_injective.2 m.injective (h2.trans hmΛ.symm)
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq
