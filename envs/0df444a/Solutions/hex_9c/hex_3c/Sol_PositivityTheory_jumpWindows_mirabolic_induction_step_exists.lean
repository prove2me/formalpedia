-- Prove2me | solution 1 for PositivityTheory.jumpWindows.mirabolic_induction_step_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:47:28.194539+00:00
-- url     : https://prove2.me/submissions/d02a8087-e2ce-46e4-a8b2-3ef3240b8242

import Definitions.hex_09.hex_ee.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_IntegralMem
import Definitions.hex_67.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_BlkUInvVal
import Definitions.hex_c5.hex_4b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_CornerBlockIndex
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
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
import Theorems.hex_6b.hex_65.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_bet_apply
import Theorems.hex_ec.hex_71.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_bet_nondeg
import Theorems.hex_6b.hex_d1.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_blkU_inv_val
import Theorems.hex_ba.hex_01.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_blkU_val
import Theorems.hex_c6.hex_1a.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_blk_uM
import Theorems.hex_55.hex_c8.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_block_index_eq_corner_iff
import Theorems.hex_8d.hex_a8.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_cd_cut
import Theorems.hex_37.hex_47.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_cd_sI
import Theorems.hex_50.hex_ee.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_cd_sM
import Theorems.hex_fb.hex_a3.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_contOn_uM
import Theorems.hex_5c.hex_d0.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_integral_mem
import Theorems.hex_a5.hex_9e.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_isOpen_O
import Theorems.hex_64.hex_a7.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_lastE_eq
import Theorems.hex_ca.hex_9e.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_mir_mul
import Theorems.hex_cb.hex_89.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_nhds_good
import Theorems.hex_16.hex_b1.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_orb_sI
import Theorems.hex_45.hex_d0.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_uM_e
import Theorems.hex_87.hex_55.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_xi_one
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open CornerBlockIndex
namespace PositivityTheory.jumpWindows
theorem _root_.solution : S2 → S3 → S5 → S6 → S8 → MirabolicColumnBlock → S7 := by
  intro h2 h3 h5 h6 h8 h10 ι _ a X _ _ _ ρ hρ m hm χ hχc hχn hχnd U hU
  obtain ⟨l, hl⟩ := h8 ι χ hχc hχn
  have hβ : ∀ y : CornerBlockIndex.V ι a m, (∀ x, CornerBlockIndex.bet (a := a) (m := m) l x y = 0) → y = 0 :=
    CornerBlockIndex.bet_nondeg hm hχnd hl
  let μ : Measure (CornerBlockIndex.V ι a m) := Measure.addHaar
  obtain ⟨c, hc0, hc⟩ := h5 (CornerBlockIndex.V ι a m) μ (CornerBlockIndex.bet l) hβ
  obtain ⟨f, hfW, hfc, hfd, hfr, hfe⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (CornerBlockIndex.nhds_good hm hU)
  let η : CornerBlockIndex.V ι a m → ℂ := fun x => (f x : ℂ)
  have hηd : ContDiff ℝ ∞ η := Complex.ofRealCLM.contDiff.comp hfd
  have hηc : HasCompactSupport η := hfc.comp_left Complex.ofReal_zero
  have hηO : tsupport η ⊆ CornerBlockIndex.O ι hm :=
    (tsupport_comp_subset Complex.ofReal_zero f).trans (hfW.trans Set.inter_subset_left)
  have hfO : tsupport f ⊆ CornerBlockIndex.O ι hm := hfW.trans Set.inter_subset_left
  have hne : ∀ x, η x ≠ 0 → x ∈ tsupport f := by
    intro x hx
    apply subset_tsupport
    intro h0
    apply hx
    simp [η, h0]
  refine ⟨fun h => η (CornerBlockIndex.xi hm h), fun h => h * (CornerBlockIndex.uM hm (CornerBlockIndex.xi hm h))⁻¹, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [η, CornerBlockIndex.xi_one, hfe]
  · simp [CornerBlockIndex.xi_one, CornerBlockIndex.uM_e]
  · intro h hb hη
    exact CornerBlockIndex.mir_mul hm hb (hfO (hne _ hη))
  · intro h
    exact ⟨f (CornerBlockIndex.xi hm h), (hfr ⟨_, rfl⟩).1, rfl⟩
  · refine ⟨CornerBlockIndex.uM hm '' tsupport f, ?_, ?_, ?_, ?_⟩
    · exact hfc.isCompact.image_of_continuousOn ((CornerBlockIndex.contOn_uM hm).mono hfO)
    · rintro _ ⟨x, hx, rfl⟩
      exact (hfW hx).2
    · rintro _ ⟨x, _, rfl⟩
      exact CornerBlockIndex.blk_uM hm x
    · intro h _ hη
      exact ⟨_, ⟨_, hne _ hη, rfl⟩, by group⟩
  · intro v hv
    let F : CornerBlockIndex.V ι a m → X := fun x => η x • orb ρ v (CornerBlockIndex.sI hm x)
    have hFd : ContDiff ℝ ∞ F := CornerBlockIndex.cd_cut hm hv hηd hηO
    have hFc : HasCompactSupport F := hηc.smul_right
    obtain ⟨𝒢, h𝒢, hG⟩ := h6 ι a X ρ hρ (CornerBlockIndex.V ι a m) μ (CornerBlockIndex.bet l) hβ (CornerBlockIndex.O ι hm) (CornerBlockIndex.sI hm)
      (CornerBlockIndex.sM hm) (CornerBlockIndex.isOpen_O hm) (CornerBlockIndex.cd_sI hm) (CornerBlockIndex.cd_sM hm).contDiffOn
      (fun x hx => CornerBlockIndex.sI_mul_sM hm hx)
    have hGmem : FT μ (CornerBlockIndex.bet l) F ∈ 𝒢 := hG η v hηd hηc hηO hv
    obtain ⟨hint, hsm⟩ := h3 ι a X ρ hρ (CornerBlockIndex.V ι a m) μ (fun y => blkU y) (CornerBlockIndex.Lb hm)
      (CornerBlockIndex.blkU_val hm) (CornerBlockIndex.blkU_inv_val hm) 𝒢 h𝒢 _ hGmem
    have hFint : ∀ y, Integrable (fun x => Complex.exp (-↑((CornerBlockIndex.bet l x) y) * Complex.I) • F x) μ := by
      intro y
      apply Continuous.integrable_of_hasCompactSupport
      · exact Continuous.smul (by fun_prop) hFd.continuous
      · exact hFc.smul_left
    refine ⟨c⁻¹ • ∫ y, ρ (blkU y) (FT μ (CornerBlockIndex.bet l) F y) ∂μ, (h2 ι a X ρ hρ).2.2.1 _ _ hsm, ?_⟩
    intro Y hYc hYinv hvY
    have hFY : ∀ x, F x ∈ Y := by
      intro x
      apply Y.smul_mem
      unfold orb
      split_ifs
      · exact hYinv _ _ hvY
      · exact Y.zero_mem
    have hGY : ∀ y, FT μ (CornerBlockIndex.bet l) F y ∈ Y := fun y =>
      CornerBlockIndex.integral_mem hYc (hFint y) (fun x => Y.smul_mem _ (hFY x))
    refine ⟨Y.smul_mem _ (CornerBlockIndex.integral_mem hYc hint (fun y => hYinv _ _ (hGY y))), ?_⟩
    intro Λ hΛ h hb
    let L : X →L[ℂ] ℂ := Λ.comp (ρ h)
    let φ : CornerBlockIndex.V ι a m → ℂ := fun x => L (F x)
    have hφd : ContDiff ℝ ∞ φ := (L.restrictScalars ℝ).contDiff.comp hFd
    have hφc : HasCompactSupport φ := hFc.comp_left (map_zero L)
    have hkey : ∀ y, L (ρ (blkU y) (FT μ (CornerBlockIndex.bet l) F y)) =
        Complex.exp (↑((CornerBlockIndex.bet l (CornerBlockIndex.xi hm h)) y) * Complex.I) * FT μ (CornerBlockIndex.bet l) φ y := by
      intro y
      obtain ⟨y', hcomm, hy'⟩ := (h10 (ι → ℂ) a (m + 1)).2.2.2.2.2.2.2 h hb y
      have ht0 : ((CornerBlockIndex.t0 hm : UnipotentBlockColumnIndex a (m + 1) (m + 1)) : Fin a × Fin a).1 = CornerBlockIndex.mm hm :=
        (CornerBlockIndex.block_index_eq_corner_iff hm _).1 rfl
      have e1 : L (ρ (blkU y) (FT μ (CornerBlockIndex.bet l) F y)) =
          Λ (ρ (blkU y') (ρ h (FT μ (CornerBlockIndex.bet l) F y))) := by
        simp only [L, ContinuousLinearMap.comp_apply]
        rw [← ContinuousLinearMap.mul_apply, ← map_mul, hcomm, map_mul, ContinuousLinearMap.mul_apply]
      have e2 : Λ (ρ h (FT μ (CornerBlockIndex.bet l) F y)) = FT μ (CornerBlockIndex.bet l) φ y := by
        show L (∫ x, Complex.exp (-↑((CornerBlockIndex.bet l x) y) * Complex.I) • F x ∂μ) = _
        rw [← L.integral_comp_comm (hFint y)]
        unfold FT
        congr 1
        funext x
        exact L.map_smul _ _
      rw [e1, hΛ _ (hYinv _ _ (hGY y)), e2, CornerBlockIndex.lastE_eq hm, hy', ht0, hl, CornerBlockIndex.bet_apply]
      rfl
    have hmain : Λ (ρ h (c⁻¹ • ∫ y, ρ (blkU y) (FT μ (CornerBlockIndex.bet l) F y) ∂μ)) = φ (CornerBlockIndex.xi hm h) := by
      have : Λ (ρ h (c⁻¹ • ∫ y, ρ (blkU y) (FT μ (CornerBlockIndex.bet l) F y) ∂μ)) =
          c⁻¹ * ∫ y, L (ρ (blkU y) (FT μ (CornerBlockIndex.bet l) F y)) ∂μ := by
        rw [L.integral_comp_comm hint]
        simp only [L, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
      rw [this]
      simp_rw [hkey]
      rw [hc φ hφd hφc (CornerBlockIndex.xi hm h)]
      field_simp
    rw [hmain]
    show L (η (CornerBlockIndex.xi hm h) • orb ρ v (CornerBlockIndex.sI hm (CornerBlockIndex.xi hm h))) = _
    rw [map_smul, smul_eq_mul]
    by_cases h0 : η (CornerBlockIndex.xi hm h) = 0
    · simp [h0]
    · congr 1
      rw [CornerBlockIndex.orb_sI hm ρ v (hfO (hne _ h0))]
      simp only [L, ContinuousLinearMap.comp_apply, map_mul, ContinuousLinearMap.mul_apply]
end PositivityTheory.jumpWindows
