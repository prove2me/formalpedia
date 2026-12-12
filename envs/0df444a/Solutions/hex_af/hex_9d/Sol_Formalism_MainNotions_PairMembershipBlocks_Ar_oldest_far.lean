-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Ar.oldest_far
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:05:40.260329+00:00
-- url     : https://prove2.me/submissions/6d216825-47c1-4680-b491-559cc3ea8b94

import Definitions.hex_cd.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValSCongrSupp
import Definitions.hex_10.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_OldestFar
import Theorems.hex_7c.hex_8c.Thm_Formalism_MainNotions_PairMembershipBlocks_Ar_filt_card
import Theorems.hex_86.hex_63.Thm_Formalism_MainNotions_PairMembershipBlocks_Ar_first_gap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_12.hex_ef.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_zero
import Theorems.hex_ad.hex_d6.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_congr
import Theorems.hex_c1.hex_8e.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_zero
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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


section
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.PairMembershipBlocks.Ar
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
section Geo
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
private theorem llPos_mem_LLset (j : ℤ) (l : ℕ) (hl : l < (Fr.LLset j).card) :
    llPos Fr j l ∈ Fr.LLset j := by
  unfold llPos
  rw [List.getD_eq_getElem _ _ (by rw [Finset.length_sort]; exact hl)]
  exact (Finset.mem_sort _).mp (List.getElem_mem _)
private theorem llPos_injOn (j : ℤ) (a b : ℕ) (ha : a < (Fr.LLset j).card)
    (hb : b < (Fr.LLset j).card) (h : llPos Fr j a = llPos Fr j b) : a = b := by
  unfold llPos at h
  rw [List.getD_eq_getElem _ _ (by rw [Finset.length_sort]; exact ha),
    List.getD_eq_getElem _ _ (by rw [Finset.length_sort]; exact hb)] at h
  exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp h
private theorem llPos_zero_le_of_mem (j : ℤ) (hc : 0 < (Fr.LLset j).card) :
    ∀ z ∈ Fr.LLset j, llPos Fr j 0 ≤ z := by
  classical
  intro z hz
  by_contra hzx
  push_neg at hzx
  have hx := llPos_mem_LLset (Fr := Fr) j 0 hc
  have hf := filt_card (Fr := Fr) j 0 hc
  have hsub : ({z, llPos Fr j 0} : Finset ℤ) ⊆ (Fr.LLset j).filter (· ≤ llPos Fr j 0) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hz, hzx.le⟩
    · exact Finset.mem_filter.mpr ⟨hx, le_rfl⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hzx.ne] at h2
  omega
private theorem lt_sort_getD_of_le_card_filter_gt (S : Finset ℤ) (c : ℤ) (k : ℕ) (hk : 1 ≤ k)
    (h : k ≤ (S.filter (c < ·)).card) :
    c < (S.sort (· ≤ ·)).getD ((S.sort (· ≤ ·)).length - k) 0 := by
  classical
  set s := S.sort (· ≤ ·) with hs
  have hlen : s.length = S.card := Finset.length_sort _
  have hSk : k ≤ S.card := h.trans (Finset.card_filter_le _ _)
  have hpw : s.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hi : s.length - k < s.length := by omega
  rw [List.getD_eq_getElem _ _ hi]
  by_contra hle
  push_neg at hle
  have hsub : S.filter (c < ·) ⊆ (s.drop (s.length - k + 1)).toFinset := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have hzs : z ∈ s := by rw [hs, Finset.mem_sort]; exact hz.1
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hzs
    rw [List.mem_toFinset]
    have hmk : s.length - k < m := by
      by_contra hc
      push_neg at hc
      have h1 : s[m] ≤ s[s.length - k] := by
        rcases hc.lt_or_eq with hlt | heq
        · exact List.pairwise_iff_getElem.mp hpw m _ hm hi hlt
        · simp [heq]
      exact absurd hz.2 (not_lt.mpr (h1.trans hle))
    rw [List.mem_iff_getElem]
    refine ⟨m - (s.length - k + 1), by simp; omega, ?_⟩
    simp only [List.getElem_drop]
    congr 1
    omega
  have h2 := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  simp at h2
  omega
private theorem fr_zero_le_fr_of_valid (hV : Fr.Valid L₁ N₁) (k : ℤ) (i : ℕ) (hi : i < r) :
    Fr.fr k 0 ≤ Fr.fr k i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (ih (by omega)).trans (hV.2.2.1 k i hi).le
end Geo
section Deg
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ) {L₁ N₁ : ℕ}
end Deg
end Formalism.MainNotions.PairMembershipBlocks.Ar
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Ar
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.PairMembershipBlocks.Ar
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (j : ℤ) (i : ℕ) (hi : i < r) :
    Fr.fr (j - 1) (r - 1) + L₁ < Fr.oldest j (Fr.fr j i) := by
  classical
  have hfg := first_gap hV hr j
  have hcard : r ≤ (Fr.LLset j).card := (hV.2.2.2.2.2.2.1 j).1
  have hsep' : Fr.fr (j - 1) (r - 1) < Fr.fr j 0 := by
    have h := hV.2.2.2.1 (j - 1)
    rwa [sub_add_cancel] at h
  dsimp only [Frames.oldest]
  apply lt_sort_getD_of_le_card_filter_gt _ _ r hr
  have hsub : (Finset.range r).image (llPos Fr j) ⊆
      ({z ∈ Fr.letters j | Even z ∧ z < Fr.fr j i}).filter (Fr.fr (j - 1) (r - 1) + L₁ < ·) := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨l, hl, rfl⟩ := hz
    rw [Finset.mem_range] at hl
    have hm := llPos_mem_LLset (Fr := Fr) j l (by omega)
    have hev := ((hV.2.2.2.2.2.2.1 j).2.1 _ hm
      (Or.inl (le_trans (filt_card (Fr := Fr) j l (by omega)) (by omega)))).1
    have h0 := llPos_zero_le_of_mem (Fr := Fr) j (by omega) _ hm
    have hmI := hm
    unfold Frames.LLset at hmI
    rw [Finset.mem_filter, Finset.mem_Ioo] at hmI
    have hm1 := fr_zero_le_fr_of_valid hV (j - 1) (r - 1) (by omega)
    have hm2 := fr_zero_le_fr_of_valid hV j (r - 1) (by omega)
    have hm3 := fr_zero_le_fr_of_valid hV j i hi
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨?_, hev, by omega⟩, by omega⟩
    unfold Frames.letters
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hmI.2⟩
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  exact llPos_injOn (Fr := Fr) j a b (by simp at ha; omega) (by simp at hb; omega) hab
end Formalism.MainNotions.PairMembershipBlocks.Ar
