-- Prove2me | solution 1 for PositivityTheory.jumpWindows.lattice_open_last_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:51:29.182919+00:00
-- url     : https://prove2.me/submissions/2f324123-3ffb-4004-8dbd-a2058d048196

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_30.hex_14.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LatticeLastEntry
import Theorems.hex_45.hex_fc.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_dotp_add
import Theorems.hex_5c.hex_e5.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_dotp_sub_left
import Theorems.hex_1e.hex_f6.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_dotp_single
import Theorems.hex_eb.hex_63.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_blkU_apply
import Theorems.hex_70.hex_a2.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_blkU_injective
import Theorems.hex_ab.hex_ec.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_rowOf_one
import Theorems.hex_96.hex_e4.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_key
import Theorems.hex_44.hex_d6.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_sM_e
import Theorems.hex_77.hex_e8.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_blk_sM
import Theorems.hex_f8.hex_de.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_mir_mul
import Theorems.hex_78.hex_bf.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_contOn_sM
import Theorems.hex_10.hex_10.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_isOpen_ne_zero
import Theorems.hex_af.hex_a7.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_isCompact_lat
import Theorems.hex_36.hex_e9.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_exists_lat
import Theorems.hex_47.hex_62.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_finite_quot
import Theorems.hex_5f.hex_cd.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_ann
import Theorems.hex_da.hex_ba.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_sum_zero
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_80.hex_0b.Thm_GlobalTheory_CuspGeneric_continuous_posU
import Theorems.hex_a7.hex_ff.Thm_GlobalTheory_CuspGeneric_posU_zero
import Theorems.hex_18.hex_7b.Thm_GlobalTheory_CuspRep_eq_one_of_pow_near
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.jumpWindows
open LatticeLastEntry ValuativeRel
namespace PositivityTheory.jumpWindows
theorem _root_.solution : MirabolicColumnBlock → S9 := by
  intro hS F _ _ _ _ a m hk χ hχc hχ1 X _ _ ρ U hU
  classical
  obtain ⟨x0, hx0⟩ := hχ1
  obtain ⟨e, he⟩ : ∃ e : UnipotentBlockColumnIndex a (m + 1) (m + 1) → F, e = Pi.single (t0 hk) 1 := ⟨_, rfl⟩
  have he1 : sM hk e = 1 := by rw [he]; exact sM_e hk
  have hrow1 : rowOf hk (1 : GL (Fin a) F) = e := by rw [he]; exact rowOf_one hk
  have hdot : ∀ y, dotp e y = y (t0 hk) := by intro y; rw [he]; exact dotp_single _ y
  have he0 : e (t0 hk) ≠ 0 := by simp [he]
  have hW0 : {y : UnipotentBlockColumnIndex a (m + 1) (m + 1) → F | blkU y ∈ U ∧ ‖χ (y (t0 hk)) - 1‖ < 1 / 2} ∈
      𝓝 (0 : UnipotentBlockColumnIndex a (m + 1) (m + 1) → F) := by
    refine Filter.inter_mem ?_ ?_
    · have hc : Continuous (blkU : (UnipotentBlockColumnIndex a (m + 1) (m + 1) → F) → GL (Fin a) F) := continuous_posU (isNil_blk a (m + 1) (m + 1))
      refine hc.continuousAt.preimage_mem_nhds ?_
      have h1 : (blkU (0 : UnipotentBlockColumnIndex a (m + 1) (m + 1) → F) : GL (Fin a) F) = 1 := posU_zero (isNil_blk a (m + 1) (m + 1))
      rw [h1]; exact hU
    · have ho : IsOpen {y : UnipotentBlockColumnIndex a (m + 1) (m + 1) → F | ‖χ (y (t0 hk)) - 1‖ < 1 / 2} :=
        isOpen_lt ((hχc.comp (continuous_apply (t0 hk))).sub continuous_const).norm continuous_const
      exact ho.mem_nhds (by simp)
  obtain ⟨d, hd0, hd⟩ := exists_lat hW0 (t0 hk)
  have hopen : IsOpen {ξ : UnipotentBlockColumnIndex a (m + 1) (m + 1) → F | ξ (t0 hk) ≠ 0} :=
    isOpen_ne_zero.preimage (continuous_apply (t0 hk))
  have hW1 : (fun ζ => e + ζ) ⁻¹' ({ξ : UnipotentBlockColumnIndex a (m + 1) (m + 1) → F | ξ (t0 hk) ≠ 0} ∩ sM hk ⁻¹' U) ∈
      𝓝 (0 : UnipotentBlockColumnIndex a (m + 1) (m + 1) → F) := by
    have hca : ContinuousAt (sM hk) e := (contOn_sM hk).continuousAt (hopen.mem_nhds he0)
    have h1 : sM hk ⁻¹' U ∈ 𝓝 e := hca.preimage_mem_nhds (by rw [he1]; exact hU)
    refine (continuous_const_add e).continuousAt.preimage_mem_nhds ?_
    rw [add_zero]; exact Filter.inter_mem (hopen.mem_nhds he0) h1
  obtain ⟨ε, hε0, hε⟩ := exists_lat hW1 (t0 hk)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ValueGroupWithZero F, Γ = max (valuation F d) (valuation F (x0 / ε)) := ⟨_, rfl⟩
  have hdΓ : valuation F d ≤ Γ := hΓ ▸ le_max_left _ _
  have hxΓ : valuation F (x0 / ε) ≤ Γ := hΓ ▸ le_max_right _ _
  obtain ⟨L, hL⟩ : ∃ L : AddSubgroup (UnipotentBlockColumnIndex a (m + 1) (m + 1) → F), L = lat Γ := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ : ∃ L0 : AddSubgroup (UnipotentBlockColumnIndex a (m + 1) (m + 1) → F), L0 = lat (valuation F d) := ⟨_, rfl⟩
  have hd0' : valuation F d ≠ 0 := by simpa using hd0
  have : Finite (L ⧸ L0.addSubgroupOf L) := by rw [hL, hL0]; exact finite_quot hd0'
  let _ : Fintype (L ⧸ L0.addSubgroupOf L) := Fintype.ofFinite _
  have hχ0 : ∀ y ∈ L0, χ (y (t0 hk)) = 1 := by
    intro y hy
    refine GlobalTheory.CuspRep.eq_one_of_pow_near fun n => ?_
    rw [← AddChar.map_nsmul_eq_pow]
    have hn : n • y ∈ L0 := L0.nsmul_mem hy n
    rw [hL0] at hn
    exact (hd hn).2
  have hU0 : ∀ y ∈ L0, blkU y ∈ U := fun y hy => (hd (hL0 ▸ hy)).1
  let P1 : (UnipotentBlockColumnIndex a (m + 1) (m + 1) → F) → Prop := fun ξ => ∀ y ∈ L, χ (dotp (ξ - e) y) = 1
  have hP1 : ∀ ξ, P1 ξ → ξ (t0 hk) ≠ 0 ∧ sM hk ξ ∈ U ∧
      ξ - e ∈ (lat (valuation F ε) : AddSubgroup (UnipotentBlockColumnIndex a (m + 1) (m + 1) → F)) := by
    intro ξ hξ
    have hm := ann χ x0 hx0 ε hε0 Γ hxΓ (ξ - e) (fun y hy => hξ y (hL ▸ hy))
    have h2 := hε hm
    have h3 : e + (ξ - e) = ξ := by abel
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, h3] at h2
    exact ⟨h2.1, h2.2, hm⟩
  let N : ℝ := (Fintype.card (L ⧸ L0.addSubgroupOf L) : ℝ)
  let T : Finset (GL (Fin a) F) := Finset.univ.image fun q : L ⧸ L0.addSubgroupOf L =>
    blkU ((Quotient.out q : L) : UnipotentBlockColumnIndex a (m + 1) (m + 1) → F)
  let c : GL (Fin a) F → ℂ := fun g => χ (-(g.val (t0 hk).1.1 (t0 hk).1.2))
  let η : GL (Fin a) F → ℂ := fun h => ((if GlobalTheory (m + 1) h ∧ P1 (rowOf hk h) then N else 0 : ℝ) : ℂ)
  let r : GL (Fin a) F → GL (Fin a) F := fun h =>
    if GlobalTheory (m + 1) h ∧ P1 (rowOf hk h) then h * (sM hk (rowOf hk h))⁻¹ else 1
  have hblk1 : GlobalTheory (m + 1) (1 : GL (Fin a) F) := fun i j _ => rfl
  have hP1one : P1 (rowOf hk (1 : GL (Fin a) F)) := by
    intro y _
    rw [hrow1, sub_self]
    simp [dotp]
  have hN : N ≠ 0 := by
    simp only [N]; exact_mod_cast Fintype.card_ne_zero
  have hc1 : ∀ y, c (blkU y) = χ (-(y (t0 hk))) := by
    intro y; simp only [c]; rw [blkU_apply]
  refine ⟨T, c, η, r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [η, if_pos (And.intro hblk1 hP1one)]; exact_mod_cast hN
  · simp only [r, if_pos (And.intro hblk1 hP1one)]; rw [hrow1, he1]; simp
  · intro h hh hη
    have hc : GlobalTheory (m + 1) h ∧ P1 (rowOf hk h) := by
      by_contra hc; exact hη (by simp [η, hc])
    simp only [r, if_pos hc]
    exact mir_mul hk h hh (hP1 _ hc.2).1
  · intro h
    refine ⟨if GlobalTheory (m + 1) h ∧ P1 (rowOf hk h) then N else 0, ?_, rfl⟩
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  · refine ⟨(fun ζ => sM hk (e + ζ)) '' (lat (valuation F ε) : AddSubgroup (UnipotentBlockColumnIndex a (m + 1) (m + 1) → F)),
      ?_, ?_, ?_, ?_⟩
    · refine (isCompact_lat _).image_of_continuousOn ?_
      refine (contOn_sM hk).comp (continuous_const_add e).continuousOn ?_
      intro ζ hζ; exact (hε hζ).1
    · rintro _ ⟨ζ, hζ, rfl⟩; exact (hε hζ).2
    · rintro _ ⟨ζ, hζ, rfl⟩; exact blk_sM hk _
    · intro h hh hη
      have hc : GlobalTheory (m + 1) h ∧ P1 (rowOf hk h) := by
        by_contra hc; exact hη (by simp [η, hc])
      refine ⟨sM hk (rowOf hk h), ⟨rowOf hk h - e, (hP1 _ hc.2).2.2, ?_⟩, ?_⟩
      · show sM hk (e + (rowOf hk h - e)) = _
        congr 1; abel
      · simp only [r, if_pos hc]
        exact (inv_mul_cancel_right _ _).symm
  · intro v hv Y hY hvY Λ hΛ h hh
    have hsum : Λ (ρ h (∑ t ∈ T, c t • ρ t v)) =
        (∑ q : L ⧸ L0.addSubgroupOf L,
          χ (dotp (rowOf hk h - e) ((Quotient.out q : L) : UnipotentBlockColumnIndex a (m + 1) (m + 1) → F))) * Λ (ρ h v) := by
      rw [Finset.sum_image]
      · rw [map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [map_smul, map_smul, smul_eq_mul, key hS hk χ ρ Y hY Λ hΛ h hh v hvY, hc1, dotp_sub_left, hdot,
          sub_eq_neg_add, AddChar.map_add_eq_mul, mul_assoc]
      · intro q _ q' _ hqq
        exact Quotient.out_injective (Subtype.ext (blkU_injective hqq))
    by_cases hc : GlobalTheory (m + 1) h ∧ P1 (rowOf hk h)
    · have hall : ∀ q : L ⧸ L0.addSubgroupOf L,
          χ (dotp (rowOf hk h - e) ((Quotient.out q : L) : UnipotentBlockColumnIndex a (m + 1) (m + 1) → F)) = 1 :=
        fun q => hc.2 _ (Quotient.out q).2
      have hfix : ρ h v = ρ (h * (sM hk (rowOf hk h))⁻¹) v := by
        conv_lhs => rw [show h = h * (sM hk (rowOf hk h))⁻¹ * sM hk (rowOf hk h) from (inv_mul_cancel_right _ _).symm]
        rw [map_mul, Module.End.mul_apply, hv _ (hP1 _ hc.2).2.1]
      rw [hsum]
      simp only [hall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, η, r, if_pos hc, N]
      rw [hfix]
      push_cast
      rfl
    · have hηh : η h = 0 := by simp [η, hc]
      rw [hsum, hηh, zero_mul]
      have hP1' : ¬ P1 (rowOf hk h) := fun h1 => hc ⟨hh, h1⟩
      by_cases hP0 : ∀ y ∈ L0, χ (dotp (rowOf hk h) y) = 1
      · simp only [P1, not_forall] at hP1'
        obtain ⟨y1, hy1, hf1⟩ := hP1'
        rw [sum_zero L L0 (fun y => χ (dotp (rowOf hk h - e) y)) ?_ ?_ y1 hy1 hf1, zero_mul]
        · intro y y'
          rw [dotp_add, AddChar.map_add_eq_mul]
        · intro y hy
          rw [dotp_sub_left, hdot, sub_eq_add_neg, AddChar.map_add_eq_mul, hP0 y hy, AddChar.map_neg_eq_inv,
            hχ0 y hy]
          simp
      · push Not at hP0
        obtain ⟨y0, hy0, hne⟩ := hP0
        have h0 : Λ (ρ h v) = 0 := by
          have h1 := key hS hk χ ρ Y hY Λ hΛ h hh v hvY y0
          rw [hv _ (hU0 y0 hy0)] at h1
          have h2 : (1 - χ (dotp (rowOf hk h) y0)) * Λ (ρ h v) = 0 := by
            rw [sub_mul, one_mul, ← h1, sub_self]
          rcases mul_eq_zero.1 h2 with h3 | h3
          · exact absurd (sub_eq_zero.1 h3).symm hne
          · exact h3
        rw [h0, mul_zero]
end PositivityTheory.jumpWindows
