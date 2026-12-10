-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.ph_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:48:46.13882+00:00
-- url     : https://prove2.me/submissions/df36ec38-2462-499b-bb42-bcbf1e8f13dc

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_5f.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXPH
import Theorems.hex_03.hex_ab.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_floor_cap
import Theorems.hex_1d.hex_8b.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_first_row_le
import Theorems.hex_de.hex_a1.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_sum_deg_le
import Theorems.hex_2a.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_bd_J_last
import Theorems.hex_ec.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_bd_thr_last
import Theorems.hex_76.hex_0c.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_bd_J_lt
import Theorems.hex_bb.hex_4e.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_bd_thr_lt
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
import Theorems.hex_2d.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_zero
import Theorems.hex_56.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dom
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.ColumnSystems.Pf.Col
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X} (L : LvDat C0 CE1 CE2 mu X β)
    (j : Fin (numSeg X.TT)) (y : Tx X.m (L.LL j))
    (hy : y ∈ sAll (L.LL j) (BDk C0 CE1 CE2 mu X β j).T.J (BDk C0 CE1 CE2 mu X β j).T.thr)
    (hB : BLk C0 Cde CE1 CE2 X E j (β j))
    (hnum1 : (∑ l : Fin (segS X.TT j), (if (l : ℕ) < (X.seg C0 CE1 CE2 j).sigma then ((β j).sg l : ℤ) else 0)) ≤
      ⌊(((X.seg C0 CE1 CE2 j).A0 X.p : ℤ) : ℝ) - mu⌋)
    (hnum2 : ∀ i : Fin (segS X.TT j), (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma →
      (∑ l : Fin (segS X.TT j), (if (l : ℕ) ≤ (i : ℕ) then ((β j).w l : ℤ) else 0)) +
        (∑ l : Fin (segS X.TT j), (if (l : ℕ) < (X.seg C0 CE1 CE2 j).sigma then ((β j).sg l : ℤ) else 0)) ≤
        ⌊(((X.seg C0 CE1 CE2 j).A0 X.p : ℤ) : ℝ) - mu⌋)
    (hm : 2 * segS X.TT j + 1 < X.m) :
    Col.PH (L.LL j).vec (L.LL j).deg y.1.1.mu (nuS C0 CE1 CE2 mu X β j) := by
  have hvec : ∀ a, (L.LL j).vec a = decide ((a : ℕ) % 2 = 0) := fun _ => rfl
  have hw : ∀ l : Fin (segS X.TT j), (l : ℕ) < (X.seg C0 CE1 CE2 j).sigma →
      (β j).w l ≤ coarseA X.p (X.seg C0 CE1 CE2 j) (β j) l := fun l h => (hB.2.2.1 l h).2.1
  have ho : ∀ l : Fin (segS X.TT j), (X.seg C0 CE1 CE2 j).sigma ≤ (l : ℕ) →
      (β j).o l ≤ coarseA X.p (X.seg C0 CE1 CE2 j) (β j) l := fun l h => (hB.2.1 l h).1
  have ha0 : 0 ≤ a0Z C0 CE1 CE2 mu X β j := sub_nonneg.2 hnum1
  have hnu : ∀ T, T ≠ 0 → nuS C0 CE1 CE2 mu X β j T = a0Z C0 CE1 CE2 mu X β j +
      ∑ l : Fin (segS X.TT j), (if 2 * (l : ℕ) + 2 ≤ T then (zxS C0 CE1 CE2 X β j l : ℤ) else 0) := by
    intro T h
    unfold nuS
    rw [if_neg h]
  have hge : ∀ T, T ≠ 0 → a0Z C0 CE1 CE2 mu X β j ≤ nuS C0 CE1 CE2 mu X β j T := by
    intro T h
    rw [hnu T h]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => ?_)
    split_ifs
    · positivity
    · exact le_rfl
  have hfl : ∀ L0 : ℕ, (∀ l : Fin (segS X.TT j), (l : ℕ) < (X.seg C0 CE1 CE2 j).sigma → (l : ℕ) < L0) →
      ⌊((cap X.p (X.seg C0 CE1 CE2 j) (β j) L0 : ℤ) : ℝ) - mu⌋ = nuS C0 CE1 CE2 mu X β j (2 * L0 + 1) := by
    intro L0 hL
    rw [floor_cap X.p _ (β j) mu L0 hL hw ho, hnu _ (by omega)]
    rfl
  have h0 : nuS C0 CE1 CE2 mu X β j 0 = 0 := by
    unfold nuS
    rw [if_pos rfl]
  refine ⟨y.1.1.zero, y.1.1.dom, y.1.1.step, h0, ?_, ?_, ?_, hm⟩
  · intro t
    by_cases ht : t = 0
    · subst ht
      rw [h0]
      exact ha0.trans (hge _ (by omega))
    · rw [hnu t ht, hnu (t + 1) (by omega)]
      refine add_le_add_right (Finset.sum_le_sum fun l _ => ?_) _
      by_cases h : 2 * (l : ℕ) + 2 ≤ t
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h]
        split_ifs
        · positivity
        · exact le_rfl
  · intro i hi
    rw [hvec] at hi
    simp only [decide_eq_false_iff_not] at hi
    rw [hnu _ (by omega), hnu _ (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    exact if_congr (by omega) rfl rfl
  · intro i hi b
    rw [hvec] at hi
    simp only [decide_eq_true_eq] at hi
    refine (y.1.1.dom i.succ (Fin.zero_le b)).trans ?_
    have hi2 := i.2
    by_cases h1 : i.val = 2 * segS X.TT j
    · have hk := hy (Fin.last (X.seg C0 CE1 CE2 j).t)
      change ((y.1.1.mu (finPos _ ((BDk C0 CE1 CE2 mu X β j).T.J (Fin.last (X.seg C0 CE1 CE2 j).t))) 0 : ℤ) : WithTop ℤ) ≤
        (BDk C0 CE1 CE2 mu X β j).T.thr (Fin.last (X.seg C0 CE1 CE2 j).t) at hk
      rw [bd_J_last, bd_thr_last, WithTop.coe_le_coe, hfl _ (fun l _ => l.2)] at hk
      have e : finPos (2 * segS X.TT j + 1) (2 * segS X.TT j + 1) = i.succ :=
        Fin.ext (by simp only [finPos, Fin.val_succ]; omega)
      rw [e] at hk
      rw [h1]
      exact hk
    · obtain ⟨l, hl⟩ : ∃ l, i.val = 2 * l := ⟨i.val / 2, by omega⟩
      have hls : l < segS X.TT j := by omega
      by_cases h2 : l < (X.seg C0 CE1 CE2 j).sigma
      · have hf := first_row_le y.1.1 i.succ
        have e : (i.succ : Fin (2 * segS X.TT j + 1 + 1)).val = 2 * (⟨l, hls⟩ : Fin (segS X.TT j)).val + 1 := by
          simp only [Fin.val_succ]; omega
        rw [e] at hf
        have hs := sum_deg_le X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) mu (β j)
          (L.lv j) (L.jp j) ⟨l, hls⟩ h2
        have hn := hnum2 ⟨l, hls⟩ h2
        have hg := hge (i.val + 1) (by omega)
        have ha : (∑ l' : Fin (segS X.TT j), (if (l' : ℕ) ≤ ((⟨l, hls⟩ : Fin (segS X.TT j)) : ℕ) then ((β j).w l' : ℤ) else 0)) ≤
            a0Z C0 CE1 CE2 mu X β j := by
          unfold a0Z
          linarith
        exact hf.trans (hs.trans (ha.trans hg))
      · have hq : l - (X.seg C0 CE1 CE2 j).sigma < (X.seg C0 CE1 CE2 j).t := by
          unfold SegData.t; omega
        have hk := hy (⟨l - (X.seg C0 CE1 CE2 j).sigma, Nat.lt_succ_of_lt hq⟩ : Fin ((X.seg C0 CE1 CE2 j).t + 1))
        change ((y.1.1.mu (finPos _ ((BDk C0 CE1 CE2 mu X β j).T.J
          (⟨l - (X.seg C0 CE1 CE2 j).sigma, Nat.lt_succ_of_lt hq⟩ : Fin ((X.seg C0 CE1 CE2 j).t + 1)))) 0 : ℤ) : WithTop ℤ) ≤
          (BDk C0 CE1 CE2 mu X β j).T.thr
            (⟨l - (X.seg C0 CE1 CE2 j).sigma, Nat.lt_succ_of_lt hq⟩ : Fin ((X.seg C0 CE1 CE2 j).t + 1)) at hk
        rw [bd_J_lt _ _ _ _ _ _ _ hq, bd_thr_lt _ _ _ _ _ _ _ hq, WithTop.coe_le_coe] at hk
        have el : (X.seg C0 CE1 CE2 j).sigma + (l - (X.seg C0 CE1 CE2 j).sigma) = l := by omega
        rw [el, hfl l (fun l' h' => by omega)] at hk
        have e : finPos (2 * segS X.TT j + 1) (2 * l + 1) = i.succ :=
          Fin.ext (by simp only [finPos, Fin.val_succ]; omega)
        rw [e] at hk
        rw [hl]
        exact hk
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
