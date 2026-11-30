-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise723.untagStep_iter_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:55.175573+00:00
-- url     : https://prove2.me/submissions/1745c30e-b2de-4c4e-aa4f-7cc12dabf815

import Definitions.hex_b5.hex_0c.Def_Scott1980_Neighborhood_Example78
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
import Definitions.hex_a0.hex_50.Def_Scott1980_Neighborhood_Exercise723
import Theorems.hex_dd.hex_8b.Thm_Scott1980_Neighborhood_Exercise723_unnum1_spec
import Theorems.hex_f1.hex_8c.Thm_Scott1980_Neighborhood_Exercise723_unnum2_spec
import Theorems.hex_68.hex_e5.Thm_Scott1980_Neighborhood_Exercise723_untagRef_zero_case
import Theorems.hex_de.hex_38.Thm_Scott1980_Neighborhood_Exercise723_untagRef_succ_case
import Theorems.hex_46.hex_5f.Thm_Scott1980_Neighborhood_Exercise723_unnum_snd_lt_of_fst_succ
import Theorems.hex_03.hex_d3.Thm_Scott1980_Neighborhood_Exercise723_untagStep_of_done_iterate
import Theorems.hex_4a.hex_79.Thm_Scott1980_Neighborhood_Exercise723_untagStep_halt
import Theorems.hex_4d.hex_80.Thm_Scott1980_Neighborhood_Exercise723_untagStep_cont
import Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
import Theorems.hex_8d.hex_3d.Thm_Domain_Recursive_isOne_zero
import Theorems.hex_94.hex_b1.Thm_Domain_Recursive_natEqChar_eq_one_iff
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
import Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_78.hex_cb.Thm_Scott1980_Neighborhood_Exercise513_numEquiv_apply
import Theorems.hex_b8.hex_d3.Thm_Scott1980_Neighborhood_Exercise514_Fun_mono
import Theorems.hex_e8.hex_cb.Thm_Scott1980_Neighborhood_Exercise514_mem_entries
import Theorems.hex_80.hex_e1.Thm_Scott1980_Neighborhood_Exercise514_num_succ_left_gt
import Theorems.hex_ae.hex_e2.Thm_Scott1980_Neighborhood_Exercise514_tag_cons
import Theorems.hex_ad.hex_9d.Thm_Scott1980_Neighborhood_Exercise514_tag_injective
import Theorems.hex_21.hex_e7.Thm_Scott1980_Neighborhood_Exercise514_tag_nil
import Theorems.hex_f6.hex_08.Thm_Scott1980_Neighborhood_Exercise722_capNonempty_iff_consistent
import Theorems.hex_f6.hex_35.Thm_Scott1980_Neighborhood_Exercise722_catEps_accept
import Theorems.hex_14.hex_50.Thm_Scott1980_Neighborhood_Exercise722_catEps_start
import Theorems.hex_6f.hex_ef.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_none
import Theorems.hex_f4.hex_6d.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_some
import Theorems.hex_57.hex_b3.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_none
import Theorems.hex_81.hex_62.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_some
import Theorems.hex_2b.hex_c6.Thm_Scott1980_Neighborhood_Exercise722_consistentB_iff
import Theorems.hex_47.hex_92.Thm_Scott1980_Neighborhood_Exercise722_denote_emptyExpr
import Theorems.hex_06.hex_0a.Thm_Scott1980_Neighborhood_Exercise722_sigmaDFA_accepts
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_a3.hex_e0.Thm_Scott1980_Neighborhood_sumPresentation_X
attribute [local simp] Domain.Recursive.isOne_one
attribute [local simp] Domain.Recursive.isOne_zero
attribute [local simp] Domain.Recursive.natEqChar_eq_one_iff
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_succ
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_zero
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.Exercise513.numEquiv_apply
attribute [local simp] Scott1980.Neighborhood.Exercise514.mem_entries
attribute [local simp] Scott1980.Neighborhood.Exercise514.tag_cons
attribute [local simp] Scott1980.Neighborhood.Exercise514.tag_nil
attribute [local simp] Scott1980.Neighborhood.Exercise722.capNonempty_iff_consistent
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_accept
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_start
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.consistentB_iff
attribute [local simp] Scott1980.Neighborhood.Exercise722.denote_emptyExpr
attribute [local simp] Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal
attribute [local simp] Scott1980.Neighborhood.sumPresentation_X



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise723
open Scott1980.Neighborhood Example78 NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise513 (tri num numP unnum nextCell numP_unnum)
open Scott1980.Neighborhood.Exercise514 (tag tag_nil tag_cons Fun Fun_mono entries
  num_succ_left_gt tag_injective)
namespace Scott1980.Neighborhood.Exercise723
theorem _root_.solution : ∀ c, ∀ fuel r v : ℕ, c ≤ fuel →
    untagStep^[fuel + 1] (Nat.pair c (Nat.pair 0 (Nat.pair r v))) =
      Nat.pair (untagRef c).2 (Nat.pair 1
        (Nat.pair ((untagRef c).1.foldl (fun acc x => Nat.pair x acc + 1) r) (untagRef c).2)) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro fuel r v hfuel
    set w : ℕ := Nat.pair c (Nat.pair 0 (Nat.pair r v)) with hw
    have hw1 : w.unpair.1 = c := by rw [hw, unpair_pair_fst]
    have hw2 : w.unpair.2.unpair.1 = 0 := by rw [hw]; simp only [unpair_pair_snd, unpair_pair_fst]
    have hw3 : w.unpair.2.unpair.2.unpair.1 = r := by
      rw [hw]; simp only [unpair_pair_snd, unpair_pair_fst]
    have hw4 : w.unpair.2.unpair.2.unpair.2 = v := by
      rw [hw]; simp only [unpair_pair_snd]
    rw [Function.iterate_succ_apply]
    rcases hc : (unnum c).1 with _ | k
    · have ha0 : unnum1 w.unpair.1 = 0 := by rw [hw1, unnum1_spec, hc]
      have hstep : untagStep w = Nat.pair (unnum c).2 (Nat.pair 1 (Nat.pair r (unnum c).2)) := by
        rw [untagStep_halt hw2 ha0, hw1, hw3, unnum2_spec]
      rw [hstep]
      have hdone1 : (Nat.pair (unnum c).2
          (Nat.pair 1 (Nat.pair r (unnum c).2))).unpair.2.unpair.1 = 1 := by
        simp only [unpair_pair_snd, unpair_pair_fst]
      rw [untagStep_of_done_iterate _ hdone1, untagRef_zero_case hc, List.foldl_nil]
    · have hak : unnum1 w.unpair.1 = k + 1 := by rw [hw1, unnum1_spec, hc]
      set b : ℕ := (unnum c).2 with hbdef
      have hblt : b < c := unnum_snd_lt_of_fst_succ hc
      have hc1 : 1 ≤ c := by omega
      have hstep : untagStep w = Nat.pair b (Nat.pair 0 (Nat.pair (Nat.pair k r + 1) v)) := by
        rw [untagStep_cont hw2 hak, hw1, hw3, hw4, unnum2_spec]
      rw [hstep]
      rcases fuel with _ | fuel'
      · omega
      · have hble : b ≤ fuel' := by omega
        have hihb := ih b hblt fuel' (Nat.pair k r + 1) v hble
        rw [hihb]
        have href := untagRef_succ_case (c := c) (k := k) hc
        rw [← hbdef] at href
        rw [href, List.foldl_cons]
end Scott1980.Neighborhood.Exercise723
