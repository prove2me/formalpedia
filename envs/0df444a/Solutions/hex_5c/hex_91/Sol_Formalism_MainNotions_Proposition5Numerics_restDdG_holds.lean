-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.restDdG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:42:06.64074+00:00
-- url     : https://prove2.me/submissions/3baa59a9-88de-46b9-ae8a-9e1397718fc8

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Theorems.hex_21.hex_85.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_multideg_mapDomain_le
import Theorems.hex_b1.hex_b0.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_sumIteLe
import Theorems.hex_18.hex_1b.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_sumIteZero
import Theorems.hex_22.hex_6e.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_multideg_of_mem_Pol
import Theorems.hex_b3.hex_21.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_real_le
import Theorems.hex_87.hex_d1.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_fr_le
import Theorems.hex_3f.hex_b2.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_fr_inj
import Theorems.hex_4c.hex_f4.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_eq_fr
import Theorems.hex_23.hex_ea.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_llPos_mem
import Theorems.hex_85.hex_9a.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_llPos_inj
import Theorems.hex_8d.hex_f5.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_exists_llPos
import Theorems.hex_ef.hex_e6.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_posOf_add_n
import Theorems.hex_b2.hex_4c.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_shift
import Theorems.hex_d6.hex_bb.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_ph_monomial_one
import Theorems.hex_73.hex_65.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_le_multideg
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
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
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



set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open DdG
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution : RestDdG := by
  intro p _ n' r K _ _ _ O _ _ _ _S Fr TT L₁ L₂ N₁ G' deg d Y cP hF J _ Dt dPl dNo ka rho No Go hMH
  obtain ⟨⟨hTied, -, -⟩, hBlock, -, -, hPol⟩ := hMH
  obtain ⟨hJ, hnL, -, hdd, hgP, -⟩ := hTied
  have hr : 2 ≤ r := hF.two_le_r
  obtain ⟨-, hval, -⟩ := hF.frames
  obtain ⟨-, hper, hmono, hsep, -, hgap, -⟩ := hval
  have hdeg : ∀ s, d s ≤ deg s := fun s => by
    by_cases hs : s ∈ Fr.TT
    · exact (hF.d_top s hs).le
    · rw [hF.d_off s hs]; exact Nat.zero_le _
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hblk : ∀ t : TL J Dt.nL r, lowP Fr p t * (dPl t + dNo t) ≤ deg (posOf n' (posTL Fr t)) := fun t =>
    calc lowP Fr p t * (dPl t + dNo t) ≤ ∑ c, rho (t, c) + lowP Fr p t * (dPl t + dNo t) := Nat.le_add_left _ _
      _ = d (posOf n' (posTL Fr t)) := hBlock.2 t
      _ ≤ deg (posOf n' (posTL Fr t)) := hdeg _
  intro δ hocc j x hx hWL
  obtain ⟨mo', hmo', hδ⟩ := hocc
  obtain ⟨mo, hmo, rfl⟩ : ∃ mo ∈ Go.support,
      Finsupp.mapDomain (fun v : ML J Dt.nL r × Fin r => (mlPos Fr Dt.nL v.1, v.2)) mo = mo' := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    apply (mem_support_iff.1 hmo')
    unfold xiPl
    exact coeff_rename_eq_zero _ _ _ fun u hu => by
      by_contra hc
      exact hne u (mem_support_iff.2 hc) hu
  have hEd : ∀ i, multideg (∑ v ∈ mo.support, mo v • eV Dt v) i = dPl i := by
    intro i
    have hE := hPol mo hmo
    rw [DdG.ph_monomial_one] at hE
    rw [← hdd]
    exact DdG.multideg_of_mem_Pol hE i
  have hsepj : Fr.fr (segZ j - 1) (r - 1) < Fr.fr (segZ j) 0 := by
    have := hsep (segZ j - 1)
    rwa [sub_add_cancel] at this
  have hLL : ∀ (j' : ZMod J) (l : Fin (Dt.nL j')),
      Fr.fr (segZ j' - 1) (r - 1) < llPos Fr (segZ j') l.val ∧ llPos Fr (segZ j') l.val < Fr.fr (segZ j') 0 := by
    intro j' l
    have hm := DdG.llPos_mem Fr (segZ j') l.val (by rw [← hnL j']; exact l.2)
    unfold Frames.LLset at hm
    rw [Finset.mem_filter, Finset.mem_Ioo] at hm
    exact hm.1
  rcases hWL with hW | hL
  ·
    unfold Frames.letters at hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨i, hi, rfl⟩ := DdG.eq_fr Fr hgap (by omega) (segZ j - 1) x hx.1.1 hW hx.2
    obtain ⟨m, hmv⟩ : ∃ m : Fin r, m.val = r - 1 - i := ⟨⟨r - 1 - i, by omega⟩, rfl⟩
    have hmi : r - 1 - m.val = i := by omega
    have hAB : Fr.fr (segZ j - 1) i ≤ Fr.fr (segZ j - 1) (r - 1) := DdG.fr_le Fr hmono _ (by omega) (by omega)
    have hU : ∀ y : ML J Dt.nL r, mlPos Fr Dt.nL y = (j, Fr.fr (segZ j - 1) i) → y = ML.wc (j - 1) m := by
      intro y hy
      cases y with
      | ll j'' l =>
        simp only [mlPos, Prod.mk.injEq] at hy
        obtain ⟨rfl, h2⟩ := hy
        have := (hLL j'' l).1
        omega
      | lab j'' m' =>
        simp only [mlPos, Prod.mk.injEq] at hy
        obtain ⟨rfl, h2⟩ := hy
        have := DdG.fr_le Fr hmono (segZ j'') (Nat.zero_le (r - 1 - m'.val)) (by omega)
        omega
      | wc j'' m' =>
        simp only [mlPos, Prod.mk.injEq] at hy
        obtain ⟨h1, h2⟩ := hy
        obtain rfl : j'' = j - 1 := eq_sub_of_add_eq h1
        rw [sub_add_cancel] at h2
        have := DdG.fr_inj Fr hmono (segZ j - 1) (show r - 1 - m'.val < r by omega) hi h2
        have := m'.2
        congr 1
        exact Fin.ext (by omega)
      | tp j'' m' h =>
        simp only [mlPos, Prod.mk.injEq] at hy
        obtain ⟨rfl, h2⟩ := hy
        have := DdG.fr_le Fr hmono (segZ j'') (Nat.zero_le (r - 1 - m'.val)) (by omega)
        omega
    have hV : ∀ t : TL J Dt.nL r, tlPos Fr Dt.nL t ≠ (j, Fr.fr (segZ j - 1) i) := by
      rintro ⟨j'', l | m'⟩ ht
      · simp only [tlPos, posTL, Prod.mk.injEq] at ht
        obtain ⟨rfl, h2⟩ := ht
        have := (hLL j'' l).1
        omega
      · simp only [tlPos, posTL, Prod.mk.injEq] at ht
        obtain ⟨rfl, h2⟩ := ht
        have := DdG.fr_le Fr hmono (segZ j'') (Nat.zero_le (r - 1 - m'.val)) (by omega)
        omega
    have h1 : δ (j, Fr.fr (segZ j - 1) i) ≤ ∑ c, mo (ML.wc (j - 1) m, c) := by
      rw [← hδ]
      exact DdG.multideg_mapDomain_le _ mo _ _ hU
    have h2 : dNoOf p O Fr Dt dNo (j, Fr.fr (segZ j - 1) i) = 0 := by unfold dNoOf; convert DdG.sumIteZero _ dNo _ hV
    have h3 : Dt.P (j - 1) m * ∑ c, mo (ML.wc (j - 1) m, c) ≤ dPl ⟨j - 1, Sum.inr m⟩ := by
      rw [← hEd]
      exact DdG.le_multideg Dt mo _ _ _ fun c => rfl
    have h4 := hblk ⟨j - 1, Sum.inr m⟩
    obtain ⟨s, hs, hsh⟩ := DdG.shift Fr hper hJ (j - 1)
    rw [sub_add_cancel] at hsh
    have hposTL : posTL Fr (⟨j - 1, Sum.inr m⟩ : TL J Dt.nL r) = Fr.fr (segZ j - 1) i + s := by
      show Fr.fr (segZ (j - 1)) (r - 1 - m.val) = _
      rw [hmi, (hsh i).1]
    have hlow : lowP Fr p (⟨j - 1, Sum.inr m⟩ : TL J Dt.nL r) =
        p ^ (Fr.fr (segZ j - 1) (r - 1) - Fr.fr (segZ j - 1) i).toNat := by
      show p ^ (Fr.fr (segZ (j - 1)) (r - 1) - posTL Fr (⟨j - 1, Sum.inr m⟩ : TL J Dt.nL r)).toNat = _
      rw [hposTL, (hsh (r - 1)).1]
      congr 2
      ring
    have hP : Dt.P (j - 1) m = p ^ (Fr.fr (segZ j) (r - 1) - Fr.fr (segZ j - 1) (r - 1)).toNat := by
      unfold SignedChainData.P
      rw [hgP, (hsh (r - 1)).1, (hsh (r - 1)).2]
      congr 2
      ring
    have hpos : posOf n' (posTL Fr (⟨j - 1, Sum.inr m⟩ : TL J Dt.nL r)) = posOf n' (Fr.fr (segZ j - 1) i) := by
      rw [hposTL]
      rcases hs with rfl | rfl
      · simp
      · exact DdG.posOf_add_n _
    have hBC : Fr.fr (segZ j - 1) (r - 1) < Fr.fr (segZ j) (r - 1) :=
      hsepj.trans_le (DdG.fr_le Fr hmono _ (Nat.zero_le _) (by omega))
    have hexp : (Fr.fr (segZ j - 1) (r - 1) - Fr.fr (segZ j - 1) i).toNat +
        (Fr.fr (segZ j) (r - 1) - Fr.fr (segZ j - 1) (r - 1)).toNat =
        (Fr.fr (segZ j) (r - 1) - Fr.fr (segZ j - 1) i).toNat := by
      rw [← Int.toNat_add (by linarith) (by linarith)]
      congr 1
      ring
    rw [hlow, hpos] at h4
    rw [hP] at h3
    have hnat : p ^ (Fr.fr (segZ j) (r - 1) - Fr.fr (segZ j - 1) i).toNat *
        (δ (j, Fr.fr (segZ j - 1) i) + dNoOf p O Fr Dt dNo (j, Fr.fr (segZ j - 1) i)) ≤
        deg (posOf n' (Fr.fr (segZ j - 1) i)) := by
      rw [h2, add_zero, ← hexp, pow_add]
      calc _ ≤ p ^ (Fr.fr (segZ j - 1) (r - 1) - Fr.fr (segZ j - 1) i).toNat *
              p ^ (Fr.fr (segZ j) (r - 1) - Fr.fr (segZ j - 1) (r - 1)).toNat * ∑ c, mo (ML.wc (j - 1) m, c) :=
            Nat.mul_le_mul_left _ h1
        _ ≤ p ^ (Fr.fr (segZ j - 1) (r - 1) - Fr.fr (segZ j - 1) i).toNat * dPl ⟨j - 1, Sum.inr m⟩ := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left _ h3
        _ ≤ p ^ (Fr.fr (segZ j - 1) (r - 1) - Fr.fr (segZ j - 1) i).toNat *
              (dPl ⟨j - 1, Sum.inr m⟩ + dNo ⟨j - 1, Sum.inr m⟩) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        _ ≤ _ := h4
    unfold levDeg Frames.dist
    exact DdG.real_le hp _ _ _ hnat
  ·
    obtain ⟨l0, hl0, hxl⟩ := DdG.exists_llPos Fr (segZ j) x hL
    have hl0' : l0 < Dt.nL j := by rw [hnL j]; exact hl0
    have hxI : Fr.fr (segZ j - 1) (r - 1) < x ∧ x < Fr.fr (segZ j) 0 := by
      have hm := hL
      unfold Frames.LLset at hm
      rw [Finset.mem_filter, Finset.mem_Ioo] at hm
      exact hm.1
    have hU : ∀ y : ML J Dt.nL r, mlPos Fr Dt.nL y = (j, x) → y = ML.ll j ⟨l0, hl0'⟩ := by
      intro y hy
      cases y with
      | ll j'' l =>
        simp only [mlPos, Prod.mk.injEq] at hy
        obtain ⟨rfl, h2⟩ := hy
        have := DdG.llPos_inj Fr (segZ j'') (by rw [← hnL]; exact l.2) hl0 (h2.trans hxl.symm)
        congr 1
        exact Fin.ext this
      | lab j'' m' =>
        simp only [mlPos, Prod.mk.injEq] at hy
        obtain ⟨rfl, h2⟩ := hy
        have := DdG.fr_le Fr hmono (segZ j'') (Nat.zero_le (r - 1 - m'.val)) (by omega)
        omega
      | wc j'' m' =>
        simp only [mlPos, Prod.mk.injEq] at hy
        obtain ⟨h1, h2⟩ := hy
        obtain rfl : j'' = j - 1 := eq_sub_of_add_eq h1
        rw [sub_add_cancel] at h2
        have := DdG.fr_le Fr hmono (segZ j - 1) (show r - 1 - m'.val ≤ r - 1 by omega) (by omega)
        omega
      | tp j'' m' h =>
        simp only [mlPos, Prod.mk.injEq] at hy
        obtain ⟨rfl, h2⟩ := hy
        have := DdG.fr_le Fr hmono (segZ j'') (Nat.zero_le (r - 1 - m'.val)) (by omega)
        omega
    have hV : ∀ t : TL J Dt.nL r, tlPos Fr Dt.nL t = (j, x) → t = ⟨j, Sum.inl ⟨l0, hl0'⟩⟩ := by
      rintro ⟨j'', l | m'⟩ ht
      · simp only [tlPos, posTL, Prod.mk.injEq] at ht
        obtain ⟨rfl, h2⟩ := ht
        have := DdG.llPos_inj Fr (segZ j'') (by rw [← hnL]; exact l.2) hl0 (h2.trans hxl.symm)
        rw [show l = ⟨l0, hl0'⟩ from Fin.ext this]
      · simp only [tlPos, posTL, Prod.mk.injEq] at ht
        obtain ⟨rfl, h2⟩ := ht
        have := DdG.fr_le Fr hmono (segZ j'') (Nat.zero_le (r - 1 - m'.val)) (by omega)
        omega
    have h1 : δ (j, x) ≤ ∑ c, mo (ML.ll j ⟨l0, hl0'⟩, c) := by
      rw [← hδ]
      exact DdG.multideg_mapDomain_le _ mo _ _ hU
    have h1' : ∑ c, mo (ML.ll j ⟨l0, hl0'⟩, c) ≤ dPl ⟨j, Sum.inl ⟨l0, hl0'⟩⟩ := by
      have := DdG.le_multideg Dt mo (ML.ll j ⟨l0, hl0'⟩) ⟨j, Sum.inl ⟨l0, hl0'⟩⟩ 1 fun c => rfl
      rwa [hEd, one_mul] at this
    have h2 : dNoOf p O Fr Dt dNo (j, x) ≤ dNo ⟨j, Sum.inl ⟨l0, hl0'⟩⟩ := by unfold dNoOf; convert DdG.sumIteLe _ dNo _ _ hV
    have h4 := hblk ⟨j, Sum.inl ⟨l0, hl0'⟩⟩
    have hposTL : posTL Fr (⟨j, Sum.inl ⟨l0, hl0'⟩⟩ : TL J Dt.nL r) = x := hxl
    have hlow : lowP Fr p (⟨j, Sum.inl ⟨l0, hl0'⟩⟩ : TL J Dt.nL r) = p ^ (Fr.fr (segZ j) (r - 1) - x).toNat := by
      show p ^ (Fr.fr (segZ j) (r - 1) - posTL Fr (⟨j, Sum.inl ⟨l0, hl0'⟩⟩ : TL J Dt.nL r)).toNat = _
      rw [hposTL]
    rw [hlow, hposTL] at h4
    have hnat : p ^ (Fr.fr (segZ j) (r - 1) - x).toNat * (δ (j, x) + dNoOf p O Fr Dt dNo (j, x)) ≤
        deg (posOf n' x) :=
      (Nat.mul_le_mul_left _ (Nat.add_le_add (h1.trans h1') h2)).trans h4
    unfold levDeg Frames.dist
    exact DdG.real_le hp _ _ _ hnat
end Formalism.MainNotions.Proposition5Numerics
