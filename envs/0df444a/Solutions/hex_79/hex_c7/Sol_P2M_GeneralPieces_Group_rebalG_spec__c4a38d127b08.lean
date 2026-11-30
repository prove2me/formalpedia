-- Prove2me | solution 1 for P2M_GeneralPieces_Group_rebalG_spec__c4a38d127b08
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:01:04.87622+00:00
-- url     : https://prove2.me/submissions/94887092-5e72-4374-b9b8-8a918399fa06

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_43.hex_74.Def_AppRunningTimeStatement
import Definitions.hex_50.hex_02.Def_GeneralPieces_Group_CaseI
import Definitions.hex_44.hex_84.Def_GeneralPieces_Group_CaseII
import Definitions.hex_60.hex_bf.Def_PaddedDescent_F_RebalG
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
import Mathlib.Algebra.Order.Floor.Ring
import Definitions.hex_19.hex_24.Def_GeneralPieces_Group_Lemma
import Theorems.hex_d7.hex_4c.Thm_GeneralPieces_Group_abs_toInst_merge_le
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_fa.hex_88.Thm_Groundwork_Prog_NetE_ZW_merged
import Theorems.hex_8a.hex_9e.Thm_Groundwork_Prog_NetE_cap_le
import Theorems.hex_55.hex_4f.Thm_Groundwork_Prog_NetE_lbLen_eq
import Theorems.hex_a4.hex_53.Thm_Groundwork_Prog_NetE_length_members
import Theorems.hex_3a.hex_ad.Thm_Groundwork_Prog_NetE_stLen_le
import Theorems.hex_7b.hex_2e.Thm_Groundwork_Prog_NetE_toInst_eq_mergedVal
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_63.hex_93.Thm_Groundwork_TM_beq_LR
import Theorems.hex_70.hex_73.Thm_Groundwork_TM_beq_RL
import Theorems.hex_19.hex_94.Thm_Groundwork_TM_beq_bL
import Theorems.hex_df.hex_01.Thm_Groundwork_TM_beq_bR
import Theorems.hex_e0.hex_f7.Thm_Groundwork_TM_length_mirror
import Theorems.hex_36.hex_f5.Thm_Groundwork_TM_st4_cnt
import Theorems.hex_f8.hex_6c.Thm_Groundwork_TM_st4_src
import Theorems.hex_f3.hex_a3.Thm_Groundwork_TM_st4_t1
import Theorems.hex_74.hex_94.Thm_Groundwork_TM_st4_t2
import Theorems.hex_4b.hex_17.Thm_Groundwork_TM_st_a
import Theorems.hex_68.hex_c2.Thm_Groundwork_TM_st_b
import Theorems.hex_90.hex_2a.Thm_Groundwork_TM_st_cnt
import Theorems.hex_d9.hex_56.Thm_Groundwork_TM_st_main
import Theorems.hex_7c.hex_f2.Thm_Groundwork_TM_upd4_cnt
import Theorems.hex_53.hex_c1.Thm_Groundwork_TM_upd4_src
import Theorems.hex_82.hex_28.Thm_Groundwork_TM_upd4_t1
import Theorems.hex_d2.hex_7d.Thm_Groundwork_TM_upd4_t2
import Theorems.hex_07.hex_ae.Thm_Groundwork_TM_upd_a
import Theorems.hex_88.hex_98.Thm_Groundwork_TM_upd_b
import Theorems.hex_d5.hex_c4.Thm_Groundwork_TM_upd_main
import Theorems.hex_a6.hex_56.Thm_Groundwork_TM_update_withIO
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
import Theorems.hex_ad.hex_2f.Thm_Groundwork_size_bool
import Theorems.hex_55.hex_28.Thm_Groundwork_size_inl
import Theorems.hex_f0.hex_c4.Thm_Groundwork_size_inr
import Theorems.hex_30.hex_8d.Thm_Groundwork_size_int
import Theorems.hex_53.hex_6b.Thm_Groundwork_size_list
import Theorems.hex_6a.hex_ca.Thm_Groundwork_size_nat
import Theorems.hex_c3.hex_ba.Thm_Groundwork_size_none
import Theorems.hex_4a.hex_26.Thm_Groundwork_size_prod
import Theorems.hex_96.hex_2b.Thm_Groundwork_size_some
import Theorems.hex_88.hex_ee.Thm_Groundwork_size_unit
import Theorems.hex_a0.hex_24.Thm_P2M_Groundwork_PolyT_find__e812ffd764ea
import Theorems.hex_c9.hex_4e.Thm_PaddedDescent_Col_goodG_iff
import Theorems.hex_24.hex_db.Thm_PaddedDescent_F_RebalF_cap_le
import Theorems.hex_82.hex_81.Thm_PaddedDescent_F_RebalF_mergedF_eq
import Theorems.hex_7e.hex_8b.Thm_PaddedDescent_F_RebalF_mergedP_eq
import Theorems.hex_bb.hex_08.Thm_PaddedDescent_F_RebalF_stLen_le
import Theorems.hex_d6.hex_bc.Thm_PaddedDescent_F_Table_stT1
import Theorems.hex_c4.hex_7f.Thm_PaddedDescent_F_Table_stT2
import Theorems.hex_d7.hex_2c.Thm_PaddedDescent_F_Table_stT3a
import Theorems.hex_51.hex_25.Thm_PaddedDescent_F_rng_eq
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] P2M_Groundwork_PolyT_find__e812ffd764ea
attribute [local simp] Groundwork.Host.upd_none
attribute [local simp] Groundwork.Host.withIO_none
attribute [local simp] Groundwork.Host.withIO_some
attribute [local simp] Groundwork.TM.beq_LR
attribute [local simp] Groundwork.TM.beq_RL
attribute [local simp] Groundwork.TM.beq_bL
attribute [local simp] Groundwork.TM.beq_bR
attribute [local simp] Groundwork.TM.length_mirror
attribute [local simp] Groundwork.TM.st4_cnt
attribute [local simp] Groundwork.TM.st4_src
attribute [local simp] Groundwork.TM.st4_t1
attribute [local simp] Groundwork.TM.st4_t2
attribute [local simp] Groundwork.TM.st_a
attribute [local simp] Groundwork.TM.st_b
attribute [local simp] Groundwork.TM.st_cnt
attribute [local simp] Groundwork.TM.st_main
attribute [local simp] Groundwork.TM.upd4_cnt
attribute [local simp] Groundwork.TM.upd4_src
attribute [local simp] Groundwork.TM.upd4_t1
attribute [local simp] Groundwork.TM.upd4_t2
attribute [local simp] Groundwork.TM.upd_a
attribute [local simp] Groundwork.TM.upd_b
attribute [local simp] Groundwork.TM.upd_main
attribute [local simp] Groundwork.TM.update_withIO
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words
attribute [local simp] Groundwork.size_bool
attribute [local simp] Groundwork.size_inl
attribute [local simp] Groundwork.size_inr
attribute [local simp] Groundwork.size_int
attribute [local simp] Groundwork.size_list
attribute [local simp] Groundwork.size_nat
attribute [local simp] Groundwork.size_none
attribute [local simp] Groundwork.size_prod
attribute [local simp] Groundwork.size_some
attribute [local simp] Groundwork.size_unit



set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Group
open Finset Groundwork
variable {J J' σ τ A : Type*}
open Groundwork.Prog Groundwork.Prog.NetE PaddedDescent.F PaddedDescent.F.RebalF PaddedDescent.Col
namespace GeneralPieces.Group
theorem _root_.solution {C : Type} (pad : U) (K g β : ℕ) (F : FNet C) (c : C) (N : Network (Fin g) (List Bool) (List Bool)) (P B : ℕ)
    (hK : 2 ≤ K) (hg0 : 0 < g) (hβ1 : 1 ≤ β) (hN : F.toP.Presents c N 0 0) (hS : N.Sized P B)
    (hex : ∃ x < K ^ g, goodG K g F.toP β (c, x) = true)
    (f1 : K ^ g ≤ pad.length) (f2 : 2 ^ (P * (2 * g / K)) ≤ pad.length) (f3 : 2 ^ P ≤ pad.length)
    (f4 : 2 ^ ((K - 1) * β) ≤ pad.length) :
    ∃ J, rebalG pad K g β F c = some J ∧ zval K J = N.value ∧ J.1.length = β ∧ WF K β (P * (2 * g / K) + B * g ^ 2) J := by
  have hK0 : 0 < K := by omega
  obtain ⟨x', hx', hgood'⟩ := hex
  obtain ⟨x, hfind⟩ : ∃ x, (List.range (K ^ g)).find? (fun x => goodG K g F.toP β (c, x)) = some x := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨x', List.mem_range.2 hx', hgood'⟩
  have hgood : goodG K g F.toP β (c, x) = true := List.find?_some (p := fun x => goodG K g F.toP β (c, x)) hfind
  obtain ⟨hg1, hg2⟩ := (goodG_iff F.toP hK0 hN β x).1 hgood
  obtain ⟨m, hmdef⟩ : ∃ m, m = 2 * g / K := ⟨_, rfl⟩
  rw [← hmdef] at f2 ⊢
  have hm : ∀ G, #{a : Fin g | chi hK0 x a = G} ≤ m := fun G => by
    rw [hmdef, Nat.le_div_iff_mul_le hK0, Nat.mul_comm]
    exact (hg1 G).le
  have hm' : ∀ G < K, (members K g x G).length ≤ m := fun G hG => by
    rw [length_members hK0 x ⟨G, hG⟩]; exact hm _
  have hβ' : ∀ G < K, ∀ G' < K, G ≠ G' → lbLen K g F.toP c x G G' ≤ β := fun G hG G' hG' hne => by
    have hne' : (⟨G, hG⟩ : Fin K) ≠ ⟨G', hG'⟩ := fun e => hne (congrArg Fin.val e)
    rw [lbLen_eq F.toP hK0 hN x hne']
    exact hg2 _ _ hne'
  have hentry : ∀ (G : Fin K) (θ : Fin K → List Bool), WFQ β G θ →
      mergedF pad K g F ((c, x), (G.1, List.ofFn θ)) =
        (N.merge (chi hK0 x) [] []).toInst (mD K g F.toP c x β) (mdec K g F.toP c x) G θ := by
    rintro G θ ⟨hθ, hG⟩
    rw [toInst_eq_mergedVal F.toP hK0 hN x β G θ hθ, ← mergedP_eq hN hS x β m hm' hβ' G θ hθ hG]
    refine mergedF_eq ?_ fun y i hi hW => ?_
    · exact (Nat.pow_le_pow_right (by norm_num) (PaddedDescent.F.RebalF.stLen_le hN hS (hm' G G.2))).trans f2
    · have ha : i / g < g := Nat.div_lt_of_lt_mul hi
      have hb : i % g < g := Nat.mod_lt _ hg0
      have hab : (⟨i / g, ha⟩ : Fin g) ≠ ⟨i % g, hb⟩ := by
        intro e
        have e' : i / g = i % g := congrArg Fin.val e
        simp [isW, e'] at hW
      exact (Nat.pow_le_pow_right (by norm_num) (PaddedDescent.F.RebalF.cap_le hN hS hab)).trans f3
  have habs : ∀ (G : Fin K) (θ : Fin K → List Bool), WFQ β G θ →
      (mergedF pad K g F ((c, x), (G.1, List.ofFn θ))).natAbs ≤ 2 ^ (P * m + B * g ^ 2) := by
    intro G θ hq
    rw [hentry G θ hq]
    have h : |(N.merge (chi hK0 x) [] []).toInst (mD K g F.toP c x β) (mdec K g F.toP c x) G θ| ≤ 2 ^ (P * m + B * g ^ 2) := by
      simpa only [Fintype.card_fin] using abs_toInst_merge_le N (chi hK0 x) [] [] _ _ hS hm G θ
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  refine ⟨(List.replicate β (), tabulate pad K β fun q => mergedF pad K g F ((c, x), q)), ?_, ?_, by simp, ?_⟩
  · unfold rebalG
    rw [rng_eq f1, hfind]
    rfl
  · unfold zval
    simp only [List.length_replicate]
    rw [Table.stT1 K β _ ((N.merge (chi hK0 x) [] []).toInst (mD K g F.toP c x β) (mdec K g F.toP c x))
      fun G θ hq => by rw [instOf, Table.stT2 pad K β _ f4 G θ hq, hentry G θ hq]]
    exact ZW_merged F.toP hK0 hN x β fun G G' hlt => by
      rw [lbLen_eq F.toP hK0 hN x hlt.ne]; exact hg2 _ _ hlt.ne
  · exact Table.stT3a pad K β β _ _ f4 hβ1 le_rfl habs
end GeneralPieces.Group
