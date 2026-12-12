-- Prove2me | solution 1 for Formalism.MainNotions.NormalSetCounting.gT_posTL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:09:40.823181+00:00
-- url     : https://prove2.me/submissions/7155f782-17c1-4f29-851b-16f00a891d44

import Definitions.hex_6b.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_TlNonempty
import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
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
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_3f.hex_b2.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_fr_inj
import Theorems.hex_87.hex_d1.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_fr_le
import Theorems.hex_85.hex_9a.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_llPos_inj
import Theorems.hex_23.hex_ea.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_llPos_mem
import Theorems.hex_d1.hex_59.Thm_Formalism_MainNotions_Proposition5Numerics_fr_le
import Theorems.hex_0b.hex_c5.Thm_Formalism_MainNotions_Proposition5Numerics_llPos_inj
import Theorems.hex_65.hex_ff.Thm_Formalism_MainNotions_Proposition5Numerics_llPos_mem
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
namespace Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks
section Congr
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ}
end Congr
section Geo
variable {n' r : ℕ} [NeZero n'] [NeZero r] {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}
private theorem posTL_mem_Ioc_fr_last (hV : Fr.Valid L₁ N₁) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (t : TL J nL r) :
    Fr.fr (segZ t.1 - 1) (r - 1) < posTL Fr t ∧ posTL Fr t ≤ Fr.fr (segZ t.1) (r - 1) := by
  have hr : 0 < r := NeZero.pos r
  have hmono := hV.2.2.1
  obtain ⟨j, s⟩ := t
  have hgap : Fr.fr (segZ j - 1) (r - 1) < Fr.fr (segZ j) 0 := by
    have h := hV.2.2.2.1 (segZ j - 1)
    simpa using h
  cases s with
  | inl l =>
    have hmem := DdG.llPos_mem Fr (segZ j) l.val (by rw [← hnL j]; exact l.isLt)
    simp only [Frames.LLset, Finset.mem_filter, Finset.mem_Ioo] at hmem
    have h0 : Fr.fr (segZ j) 0 ≤ Fr.fr (segZ j) (r - 1) := DdG.fr_le Fr hmono (segZ j) (Nat.zero_le _) (by omega)
    show Fr.fr (segZ j - 1) (r - 1) < llPos Fr (segZ j) l.val ∧ llPos Fr (segZ j) l.val ≤ Fr.fr (segZ j) (r - 1)
    exact ⟨hmem.1.1, by linarith [hmem.1.2]⟩
  | inr m =>
    have hm := m.isLt
    show Fr.fr (segZ j - 1) (r - 1) < Fr.fr (segZ j) (r - 1 - m.val) ∧
      Fr.fr (segZ j) (r - 1 - m.val) ≤ Fr.fr (segZ j) (r - 1)
    exact ⟨lt_of_lt_of_le hgap (DdG.fr_le Fr hmono (segZ j) (Nat.zero_le _) (by omega)),
      DdG.fr_le Fr hmono (segZ j) (by omega) (by omega)⟩
private theorem fr_last_strictMono (hV : Fr.Valid L₁ N₁) : StrictMono (fun s : ℤ => Fr.fr s (r - 1)) := by
  have hr : 0 < r := NeZero.pos r
  apply strictMono_int_of_lt_succ
  intro s
  exact lt_of_lt_of_le (hV.2.2.2.1 s) (DdG.fr_le Fr hV.2.2.1 (s + 1) (Nat.zero_le _) (by omega))
private theorem posTL_injective (hV : Fr.Valid L₁ N₁) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) :
    Function.Injective (posTL Fr : TL J nL r → ℤ) := by
  have hr : 0 < r := NeZero.pos r
  have hmono := hV.2.2.1
  have hsm := fr_last_strictMono hV
  have hseg : ∀ t t' : TL J nL r, posTL Fr t = posTL Fr t' → segZ t.1 ≤ segZ t'.1 := by
    intro t t' h
    by_contra hlt
    push_neg at hlt
    have h1 := posTL_mem_Ioc_fr_last hV hnL t
    have h2 := posTL_mem_Ioc_fr_last hV hnL t'
    have h3 : Fr.fr (segZ t'.1) (r - 1) ≤ Fr.fr (segZ t.1 - 1) (r - 1) := hsm.monotone (by omega)
    linarith [h1.1, h2.2]
  intro t t' h
  have hj : t.1 = t'.1 := by
    have h4 := le_antisymm (hseg t t' h) (hseg t' t h.symm)
    unfold segZ at h4
    exact ZMod.val_injective J (by exact_mod_cast h4)
  obtain ⟨j, s⟩ := t
  obtain ⟨j', s'⟩ := t'
  simp only at hj
  subst hj
  cases s with
  | inl l =>
    cases s' with
    | inl l' =>
      have h' : llPos Fr (segZ j) l.val = llPos Fr (segZ j) l'.val := h
      have he := DdG.llPos_inj Fr (segZ j) (by rw [← hnL j]; exact l.isLt) (by rw [← hnL j]; exact l'.isLt) h'
      rw [Fin.ext he]
    | inr m =>
      exfalso
      have hm := m.isLt
      have h' : llPos Fr (segZ j) l.val = Fr.fr (segZ j) (r - 1 - m.val) := h
      have hmem := DdG.llPos_mem Fr (segZ j) l.val (by rw [← hnL j]; exact l.isLt)
      simp only [Frames.LLset, Finset.mem_filter, Finset.mem_Ioo] at hmem
      have h5 := DdG.fr_le Fr hmono (segZ j) (Nat.zero_le (r - 1 - m.val)) (by omega)
      linarith [hmem.1.2]
  | inr m =>
    cases s' with
    | inl l' =>
      exfalso
      have hm := m.isLt
      have h' : Fr.fr (segZ j) (r - 1 - m.val) = llPos Fr (segZ j) l'.val := h
      have hmem := DdG.llPos_mem Fr (segZ j) l'.val (by rw [← hnL j]; exact l'.isLt)
      simp only [Frames.LLset, Finset.mem_filter, Finset.mem_Ioo] at hmem
      have h5 := DdG.fr_le Fr hmono (segZ j) (Nat.zero_le (r - 1 - m.val)) (by omega)
      linarith [hmem.1.2]
    | inr m' =>
      have hm := m.isLt
      have hm' := m'.isLt
      have h' : Fr.fr (segZ j) (r - 1 - m.val) = Fr.fr (segZ j) (r - 1 - m'.val) := h
      have he := DdG.fr_inj Fr hmono (segZ j) (by omega) (by omega) h'
      have hmm : m = m' := Fin.ext (by omega)
      rw [hmm]
end Geo
section Fac
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {n' r : ℕ} [NeZero n'] [NeZero r]
  {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) {K : ℕ} [NeZero K]
end Fac
end Formalism.MainNotions.NormalSetCounting
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks
variable {n' r : ℕ} [NeZero n'] [NeZero r] {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}
namespace Formalism.MainNotions.NormalSetCounting
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (t : TL J nL r) :
    gT Fr nL (posTL Fr t) = t := by
  unfold gT
  exact Function.leftInverse_invFun (posTL_injective hV hnL) t
end Formalism.MainNotions.NormalSetCounting
