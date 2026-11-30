-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.uniform_constant_of_master
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:24:08.313959+00:00
-- url     : https://prove2.me/submissions/3c8aa164-c383-4b96-8b59-e1e084678696

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_G_TopChoiceBounds_mem_tops_positions_iff
import Theorems.hex_e7.hex_51.Thm_Formalism_MainNotions_G_TopChoiceBounds_addOrderOf_pos_shift
import Theorems.hex_e7.hex_00.Thm_Formalism_MainNotions_G_TopChoiceBounds_mem_tops_on_orbit_iff
import Theorems.hex_3b.hex_19.Thm_Formalism_MainNotions_G_TopChoiceBounds_isV_iff_even_index
import Theorems.hex_65.hex_0d.Thm_Formalism_MainNotions_G_TopChoiceBounds_vertex_count_eq_card_tops
import Theorems.hex_f6.hex_2b.Thm_Formalism_MainNotions_G_TopChoiceBounds_forward_back_index_eq
import Theorems.hex_4f.hex_b9.Thm_Formalism_MainNotions_G_TopChoiceBounds_back_smul_eq_sub
import Theorems.hex_dd.hex_ce.Thm_Formalism_MainNotions_G_TopChoiceBounds_first_length_le_window
import Theorems.hex_b3.hex_24.Thm_Formalism_MainNotions_G_TopChoiceBounds_add_mod_left_injective
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_a2.hex_4c.Thm_Formalism_MainNotions_J_delta1_le_one
import Theorems.hex_5c.hex_64.Thm_Formalism_MainNotions_J_delta1_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (D₀ : D7) (hL : CornerGLContinuity.OrbitPositionsAndSizeBounds D₀) (r : ℕ) (h : ℝ) (hr : 1 ≤ r) (hh : 0 ≤ h) :
    ∃ Ce : ℝ, 0 < Ce ∧ ∀ (D : D7) (L : SizeData₂ D) (X : Inst D L), rG L.sc = r → hG L.sc = h → 3 ≤ L.sc.x →
      ∀ C : ℝ, Ce ≤ C → Formalism.MainNotions.AuxBlock8.adm1 D L X C := by
  classical
  obtain ⟨hpos, hsz, _⟩ := hL
  obtain ⟨Ce, hCe, hC⟩ := hsz r h hr hh
  refine ⟨Ce, hCe, ?_⟩
  intro D L X hrG hhG hx3 C hCC p hp hc hx4 hLu h3 t0 ht0 hgood
  subst hrG
  subst hhG
  have hnpos : 0 < addOrderOf (hP D p) := addOrderOf_pos_shift _
  have : NeZero (addOrderOf (hP D p)) := ⟨hnpos.ne'⟩
  have hδ0 := J.delta1_pos L.sc
  have hδ1 := J.delta1_le_one L.sc
  have hK : rG L.sc - 1 = KG L.sc := by unfold rG; omega
  have hL12 := first_length_le_window D L.sc hp hc
  have hraw : CornerGLContinuity.OrbitRaw (addOrderOf (hP D p)) (topsPos D p t0) (rG L.sc) (L1 D L.sc p) (L2 D L.sc)
      (goodU L.sc.delta1) (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x) (goodG' (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x)
      (orbitWindowCount (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x) := by
    refine ⟨hL12, hLu, rfl, h3, ?_⟩
    rw [hK]
    exact hgood
  obtain ⟨_, _, hOld, hNext, _, _⟩ := hpos _ (topsPos D p t0) _ _ _ _ _ _ _ hr hraw
  obtain ⟨_, _, _, hcnt⟩ := hC L.sc.delta1 L.sc.x hδ0 hδ1 hx3
  obtain ⟨hc1, hc2⟩ := hcnt _ (topsPos D p t0) (L2 D L.sc) (KG L.sc) h3 hgood
  have hlog : 0 < Real.log L.sc.x := Real.log_pos (by linarith)
  have huG : goodU L.sc.delta1 ≤ goodG' (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x := by
    unfold goodG' goodEll
    calc goodU L.sc.delta1 ≤ (6 * rG L.sc + 1) * goodU L.sc.delta1 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have h3' : 3 * goodG' (rG L.sc) L.sc.delta1 (hG L.sc) L.sc.x ≤ addOrderOf (hP D p) := h3
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [vertex_count_eq_card_tops X hc ht0]
    refine le_trans ?_ hc1
    have : 0 ≤ (addOrderOf (hP D p) : ℝ) * L.sc.delta1 := by positivity
    gcongr
  · rw [vertex_count_eq_card_tops X hc ht0]
    exact hc2
  · intro s hs hV
    obtain ⟨y, hy, rfl, hsT⟩ := (mem_tops_on_orbit_iff X hc ht0 s).1 hs
    have hye : Even y := (isV_iff_even_index X hc ht0 hy).1 hV
    obtain ⟨d, hd1, hdG, hdT, hdE, _, hcard⟩ := hNext y ((mem_tops_positions_iff p t0 y).2 ⟨hy, hsT⟩) hye
    have key : ∀ e : ℕ, t0 + y • hP D p + e • hP D p =
        t0 + ((y + e) % addOrderOf (hP D p)) • hP D p := by
      intro e
      rw [mod_addOrderOf_nsmul, add_nsmul, add_assoc]
    obtain ⟨hdlt, hdTT⟩ := (mem_tops_positions_iff p t0 _).1 hdT
    refine ⟨d, hd1, hdG, ?_, ?_, ?_⟩
    · rw [key]; exact hdTT
    · rw [key]; exact (isV_iff_even_index X hc ht0 hdlt).2 hdE
    · refine le_trans ?_ hcard
      apply Finset.card_le_card_of_injOn (fun e => (y + e) % addOrderOf (hP D p))
      · intro e he
        have he' := Finset.mem_filter.1 (Finset.mem_coe.1 he)
        rw [key] at he'
        rw [Finset.mem_coe, Finset.mem_inter]
        exact ⟨(mem_tops_positions_iff p t0 _).2 ⟨Nat.mod_lt _ hnpos, he'.2⟩, Finset.mem_image.2 ⟨e, he'.1, rfl⟩⟩
      · intro e1 he1 e2 he2 e
        have a1 := (Finset.mem_Ioo.1 (Finset.mem_filter.1 (Finset.mem_coe.1 he1)).1).2
        have a2 := (Finset.mem_Ioo.1 (Finset.mem_filter.1 (Finset.mem_coe.1 he2)).1).2
        exact add_mod_left_injective (by omega) (by omega) e
  · intro i hi
    obtain ⟨y, hy, rfl, hsT⟩ := (mem_tops_on_orbit_iff X hc ht0 i).1 hi
    refine lt_of_le_of_lt ?_ (hOld y ((mem_tops_positions_iff p t0 y).2 ⟨hy, hsT⟩))
    have hdn : ∀ d ∈ Finset.Icc 1 (L1 D L.sc p), d < addOrderOf (hP D p) := by
      intro d hd
      have := (Finset.mem_Icc.1 hd).2
      omega
    apply Finset.card_le_card_of_injOn
      (fun d => (y + addOrderOf (hP D p) - d) % addOrderOf (hP D p))
    · intro d hd
      have hd' := Finset.mem_coe.1 hd
      rw [Finset.mem_filter] at hd'
      have hlt := hdn d hd'.1
      have hI := Finset.mem_Icc.1 hd'.1
      rw [← back_smul_eq_sub (hP D p) t0 hlt.le] at hd'
      have hz : (y + addOrderOf (hP D p) - d) % addOrderOf (hP D p) < addOrderOf (hP D p) := Nat.mod_lt _ hnpos
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨(mem_tops_positions_iff p t0 _).2 ⟨hz, hd'.2.1⟩, (isV_iff_even_index X hc ht0 hz).1 hd'.2.2, ?_, ?_⟩
      · rw [forward_back_index_eq hy hlt]; exact hI.1
      · rw [forward_back_index_eq hy hlt]; exact hI.2
    · intro d1 hd1 d2 hd2 e
      have hd1' := Finset.mem_coe.1 hd1
      have hd2' := Finset.mem_coe.1 hd2
      rw [Finset.mem_filter] at hd1' hd2'
      have a1 := hdn d1 hd1'.1
      have a2 := hdn d2 hd2'.1
      have b1 := forward_back_index_eq hy a1
      have b2 := forward_back_index_eq hy a2
      simp only at e
      rw [e] at b1
      omega
end Formalism.MainNotions.G.TopChoiceBounds
