-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramB.local_unram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:46:19.59206+00:00
-- url     : https://prove2.me/submissions/3adba0a7-e9ab-40b0-b114-e4e8e76650fc

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Theorems.hex_a0.hex_a9.Thm_Formalism_L2_SG_Pf_LocUnramB_int_mul
import Theorems.hex_a0.hex_c3.Thm_Formalism_L2_SG_Pf_LocUnramB_isGL_mul
import Theorems.hex_d5.hex_4e.Thm_Formalism_L2_SG_Pf_LocUnramB_isGL_of_det_one
import Theorems.hex_8f.hex_76.Thm_Formalism_L2_SG_Pf_LocUnramB_isLoU_of
import Theorems.hex_9b.hex_ac.Thm_Formalism_L2_SG_Pf_LocUnramB_isUpU_of
import Theorems.hex_3d.hex_a8.Thm_Formalism_L2_SG_Pf_LocUnramB_det_loU
import Theorems.hex_2a.hex_48.Thm_Formalism_L2_SG_Pf_LocUnramB_det_upU
import Theorems.hex_7b.hex_f0.Thm_Formalism_L2_SG_Pf_LocUnramB_clsOf_triv
import Theorems.hex_90.hex_d2.Thm_Formalism_L2_SG_Pf_LocUnramB_Mono_int
import Theorems.hex_68.hex_5d.Thm_Formalism_L2_SG_Pf_LocUnramB_uLow_zero
import Theorems.hex_1b.hex_ba.Thm_Formalism_L2_SG_Pf_LocUnramB_uUp_zero
import Theorems.hex_8b.hex_17.Thm_Formalism_L2_SG_Pf_LocUnramB_orb_int
import Theorems.hex_b4.hex_2d.Thm_Formalism_L2_SG_Pf_LocUnramB_kkOrb_eq
import Theorems.hex_da.hex_17.Thm_Formalism_L2_SG_Pf_LocUnramB_loU_corner
import Theorems.hex_cf.hex_29.Thm_Formalism_L2_SG_Pf_LocUnramB_shift_isGL
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_43.hex_df.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_int_mul
import Theorems.hex_4f.hex_93.Thm_Formalism_FourierDecayAlt_P_TwoBlockPoint_int_mul
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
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
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_d5.hex_36.Thm_Formalism_L2_SG_Pf_LocModel_nIso_self_eq_one
import Theorems.hex_e5.hex_17.Thm_Formalism_L2_SG_Pf_LocModel_split_none_of_agree
import Theorems.hex_90.hex_ad.Thm_Formalism_L2_SG_Pf_LocModel_sub_iff_triv
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_97.hex_73.Thm_Formalism_MainNotions_LocalModelPeriodLattices_isLowUni_uLow
import Theorems.hex_0e.hex_f4.Thm_Formalism_MainNotions_LocalModelPeriodLattices_isUpUni_uUp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory Formalism.L2.SG.Pf.AtPt
open Formalism.L2.SG.LsDatumB
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
namespace Formalism.L2.SG.Pf.LocUnramB
theorem _root_.solution (T T' : ℕ) (w : Point D.host.E (D.R.rS + 1)) (p : PlF D) (hA : ∀ p, Agree δ M p)
    (hg : Good δ M w p) (hψ : ∀ x ∈ (M p).R, (M p).psiR x = 1) (w₀ : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1))
    (hw₀ : modPt δ T T' p w = some w₀) (τ : Option ((M p).Cls D.R.rS)) (O : Set (LsDatumB.MatP D p)) :
    fL M δ T T' p w τ O = (if O = x0L M δ T T' p w ∧ τ = LocModel.thTriv M p then 1 else 0) ∧
      gL M δ T T' p w τ O = (if O = x0L M δ T T' p w ∧ τ = LocModel.thTriv M p then 1 else 0) := by
  set H := monoW T T' w p (hA p) hg
  have hint := orb_int T T' w p (hA p) hg w₀ hw₀

  have hcls : ∀ O, IsLCls M δ T T' p w O → O = x0L M δ T T' p w := by
    rintro O ⟨Y, hYi, ⟨w₀', hw₀', xy, hxy⟩, rfl⟩
    rw [hw₀] at hw₀'
    cases hw₀'
    obtain ⟨h1, h2⟩ := hint xy.1 xy.2 (by rw [← hxy]; exact hYi)
    exact kkOrb_eq p (isLoU_of (Formalism.MainNotions.LocalModelPeriodLattices.isLowUni_uLow _)) h1
      (isUpU_of (Formalism.MainNotions.LocalModelPeriodLattices.isUpUni_uUp _ _)) h2 hxy
  have hx0 : IsLCls M δ T T' p w (x0L M δ T T' p w) :=
    ⟨modMat δ T T' p w, H.int, ⟨w₀, hw₀, (0, 0), by rw [uLow_zero, uUp_zero, Matrix.one_mul, Matrix.mul_one]⟩, rfl⟩

  obtain ⟨hY0i, ⟨w₀', hw₀', xy0, hxy0⟩, hO0⟩ : IntP M p (repL M δ T T' p w (x0L M δ T T' p w)) ∧
      InOrbP δ T T' p w (repL M δ T T' p w (x0L M δ T T' p w)) ∧
      x0L M δ T T' p w = kkOrb M p (repL M δ T T' p w (x0L M δ T T' p w)) := by
    have := hx0.choose_spec
    unfold repL
    rw [dif_pos hx0]
    exact this
  rw [hw₀] at hw₀'
  cases hw₀'
  set Y0 := repL M δ T T' p w (x0L M δ T T' p w) with hY0
  have hsD : (D.s.atP p).split = none := LocModel.split_none_of_agree (hA p) hg.1
  have hd : dfac M δ T T' p w = 1 := by unfold dfac; rw [hsD]

  have hex : ∃ xy : (Loc.IL (D.R.rS + 1) → (D.s.atP p).Ep) × (Loc.IN w₀ → (D.s.atP p).Ep),
      Y0 = Loc.uLow xy.1 * modMat δ T T' p w * Loc.uUp w₀ xy.2 := ⟨xy0, hxy0⟩
  have hph : phL M δ T T' p w Y0 = 1 := by
    unfold phL
    rw [hw₀]
    simp only
    rw [dif_pos hex, hd, one_mul]
    obtain ⟨h1, h2⟩ := hint _ _ (by rw [← hex.choose_spec]; exact hY0i)
    apply hψ
    refine (M p).R.add_mem ?_ ?_
    · unfold Loc.simpleLow
      exact (M p).R.sum_mem fun a _ => (M p).R.sum_mem fun b _ => by
        split_ifs
        · exact h1 a b
        · exact (M p).R.zero_mem
    · unfold Loc.simpleUp
      exact (M p).R.sum_mem fun a _ => (M p).R.sum_mem fun b _ => by
        split_ifs
        · exact h2 a b
        · exact (M p).R.zero_mem

  have hOK := (hA p).1
  haveI := hOK.haar.sf
  have hwt : wtL M δ T T' p w Y0 = 1 := by
    unfold wtL
    rw [hw₀]
    simp only
    have hset : {xy : (Loc.IL (D.R.rS + 1) → (D.s.atP p).Ep) × (Loc.IN w₀ → (D.s.atP p).Ep) |
        Loc.uLow xy.1 * modMat δ T T' p w * Loc.uUp w₀ xy.2 ∈ kkOrb M p Y0} =
        (Set.univ.pi fun _ => ((M p).R : Set (D.s.atP p).Ep)) ×ˢ
          (Set.univ.pi fun _ => ((M p).R : Set (D.s.atP p).Ep)) := by
      ext ⟨x, y⟩
      simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ_pi, SetLike.mem_coe]
      rw [← hO0]
      constructor
      · rintro ⟨l, ρ, hl, hρ, he⟩
        have hYint : ∀ i j, (Loc.uLow x * modMat δ T T' p w * Loc.uUp w₀ y) i j ∈ (M p).R := by
          rw [he]; exact int_mul _ (int_mul _ hl.2.2 H.int) hρ.2.2
        obtain ⟨h1, h2⟩ := hint x y hYint
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have := h1 i.1.1 i.1.2
          simp only [Loc.uLow, if_neg (ne_of_gt i.2), dif_pos i.2] at this
          exact this
        · have := h2 i.1.1 i.1.2
          simp only [Loc.uUp, if_neg (ne_of_lt i.2.1), dif_pos i.2] at this
          exact this
      · rintro ⟨hx, hy⟩
        have hL := isLoU_of (Formalism.MainNotions.LocalModelPeriodLattices.isLowUni_uLow x)
        have hN := isUpU_of (Formalism.MainNotions.LocalModelPeriodLattices.isUpUni_uUp w₀ y)
        refine ⟨Loc.uLow x, Loc.uUp w₀ y, ⟨hL.1, hL.2, fun a b => ?_⟩, ⟨hN.1, hN.2, fun a b => ?_⟩, rfl⟩
        · unfold Loc.uLow
          split_ifs
          · exact (M p).R.one_mem
          · exact hx _
          · exact (M p).R.zero_mem
        · unfold Loc.uUp
          split_ifs
          · exact (M p).R.one_mem
          · exact hy _
          · exact (M p).R.zero_mem
    rw [hset, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    simp [hOK.haar.volR]

  have hth : thL M δ T T' p w Y0 = some (LocModel.trivCls (M p) D.R.rS) := by
    obtain ⟨h1, h2⟩ := hint _ _ (by rw [← hxy0]; exact hY0i)
    have hL := isLoU_of (Formalism.MainNotions.LocalModelPeriodLattices.isLowUni_uLow xy0.1)
    have hN := isUpU_of (Formalism.MainNotions.LocalModelPeriodLattices.isUpUni_uUp w₀ xy0.2)
    unfold thL
    apply clsOf_triv
    have e : Y0 + (Matrix.of fun a b => if a = Fin.last D.R.rS ∧ b = Fin.last D.R.rS then
        cornerSh δ T T' p w else 0) =
        Loc.uLow xy0.1 * (modMat δ T T' p w + cornerM p (cornerSh δ T T' p w)) * Loc.uUp w₀ xy0.2 := by
      rw [Matrix.mul_add, Matrix.add_mul, loU_corner p _ hL hN, ← hxy0]
      rfl
    rw [e]
    exact isGL_mul _ (isGL_mul _ (isGL_of_det_one _ h1 (det_loU hL)) (shift_isGL T T' w p (hA p) hg))
      (isGL_of_det_one _ h2 (det_upU hN))

  have hnIso : ∀ τ : Option ((M p).Cls D.R.rS),
      (nIsoO M p τ (some (LocModel.trivCls (M p) D.R.rS)) : ℂ) = if τ = LocModel.thTriv M p then 1 else 0 := by
    intro τ
    cases τ with
    | none => simp [nIsoO, LocModel.thTriv]
    | some c =>
      simp only [nIsoO, LocModel.thTriv, Option.some.injEq]
      haveI hT : Subsingleton ((M p).Cok (Quotient.out (LocModel.trivCls (M p) D.R.rS))) :=
        (LocModel.sub_iff_triv (M p) _).2 (Quotient.out_eq (s := (M p).isoSetoid D.R.rS) _)
      by_cases hc : c = LocModel.trivCls (M p) D.R.rS
      · rw [if_pos hc, hc, LocModel.nIso_self_eq_one (M p) _ hT, Nat.cast_one]
      · rw [if_neg hc, Nat.cast_eq_zero]
        unfold Loc.Model.nIso
        rw [Nat.card_eq_zero]
        refine Or.inl ⟨fun φ => hc ?_⟩
        haveI : Subsingleton ((M p).Cok (Quotient.out c)) := φ.1.injective.subsingleton
        exact (Quotient.out_eq (s := (M p).isoSetoid D.R.rS) c).symm.trans
          ((LocModel.sub_iff_triv (M p) (Quotient.out c)).1 this)
  by_cases hO : O = x0L M δ T T' p w
  · subst hO
    constructor
    · unfold fL
      rw [if_pos hx0, hph, hwt, hth, hnIso]
      by_cases hτ : τ = LocModel.thTriv M p <;> simp [hτ]
    · unfold gL
      by_cases hτ : τ = LocModel.thTriv M p
      · rw [if_pos ⟨hx0, by rw [hth, hτ]; rfl⟩, hph, hwt, if_pos ⟨rfl, hτ⟩]; simp
      · rw [if_neg (fun h => hτ (by rw [← h.2, hth]; rfl)), if_neg (fun h => hτ h.2)]
  · have hn : ¬ IsLCls M δ T T' p w O := fun h => hO (hcls O h)
    constructor
    · unfold fL; rw [if_neg hn, if_neg (fun h => hO h.1)]
    · unfold gL; rw [if_neg (fun h => hn h.1), if_neg (fun h => hO h.1)]
end Formalism.L2.SG.Pf.LocUnramB
