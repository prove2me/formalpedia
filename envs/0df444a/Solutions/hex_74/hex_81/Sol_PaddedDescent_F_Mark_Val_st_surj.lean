-- Prove2me | solution 1 for PaddedDescent.F.Mark.Val.st_surj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:05:53.768306+00:00
-- url     : https://prove2.me/submissions/f60071a1-df16-4fc0-b529-1e174985c866

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Convert
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Definitions.hex_46.hex_0a.Def_PaddedDescent_F_MarkVal
import Theorems.hex_db.hex_44.Thm_PaddedDescent_F_Mark_Val_tchB_iff
import Theorems.hex_c6.hex_e8.Thm_PaddedDescent_F_Mark_Val_mem_tch
import Theorems.hex_27.hex_df.Thm_PaddedDescent_F_Mark_Val_length_st
import Theorems.hex_f3.hex_db.Thm_PaddedDescent_F_Mark_Val_getD_st_lt
import Theorems.hex_d6.hex_f1.Thm_PaddedDescent_F_Mark_Val_div_qv_lt
import Theorems.hex_c6.hex_04.Thm_PaddedDescent_F_Mark_Val_base_iff
import Theorems.hex_5b.hex_b9.Thm_PaddedDescent_F_Mark_Val_vio_iff
import Theorems.hex_52.hex_5a.Thm_PaddedDescent_F_Mark_Val_lit_lt
import Theorems.hex_41.hex_e7.Thm_PaddedDescent_F_Mark_Val_ext_of_lt
import Theorems.hex_e6.hex_1f.Thm_PaddedDescent_F_Mark_Val_ext_of_le
import Theorems.hex_e2.hex_0e.Thm_PaddedDescent_F_Mark_Val_mark_eq
import Theorems.hex_21.hex_9b.Thm_PaddedDescent_F_Mark_Val_ext_getD
import Theorems.hex_69.hex_f6.Thm_PaddedDescent_F_Mark_Val_getD_st_ge
import Theorems.hex_4d.hex_a0.Thm_PaddedDescent_F_Mark_Val_mark_getElem
import Theorems.hex_f6.hex_ab.Thm_Groundwork_PolyT_filter
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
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
attribute [local fun_prop] Groundwork.PolyT.filter
attribute [local fun_prop] Groundwork.PolyT.length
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
open PaddedDescent PaddedDescent.F PaddedDescent.F.Mark PaddedDescent.F.Mark.Val
open Groundwork Groundwork.Prog Finset PaddedDescent.F PaddedDescent.F.Mark
variable {k g n β b : ℕ} {Ls : List Fml} {y : ℕ}
namespace PaddedDescent.F.Mark.Val
theorem _root_.solution (hg : 0 < g) (hw : WfL k n Ls) {z : Fin g → List Bool}
    (hlen : ∀ a, (z a).length = qv g n + (tch g n Ls a).length) (hz : Gd g n Ls z) :
    ∃ (σ : Fin n → Bool) (P : Finset ℕ), P ⊆ vset (ext σ) Ls ∧ (fun a : Fin g => st g n Ls (ext σ) P a) = z := by
  classical
  let σ : Fin n → Bool := fun x => (z ⟨x.1 / qv g n, div_qv_lt hg x.2⟩).getD (x.1 % qv g n) false
  let P : Finset ℕ := (Finset.range (cls Ls).length).filter fun e => ∃ a : Fin g, tchB g n Ls a e = true ∧ mark g n Ls a (z a) e = true
  have key : ∀ (a : Fin g) (e : ℕ), e ∈ tch g n Ls a → decide (e ∈ P) = mark g n Ls a (z a) e := by
    intro a e he
    obtain ⟨he1, he2⟩ := mem_tch.1 he
    by_cases hm : mark g n Ls a (z a) e = true
    · rw [hm]
      exact decide_eq_true (Finset.mem_filter.2 ⟨Finset.mem_range.2 he1, a, he2, hm⟩)
    · rw [Bool.not_eq_true] at hm
      rw [hm]
      refine decide_eq_false fun h => ?_
      obtain ⟨a', h1, h2⟩ := (Finset.mem_filter.1 h).2
      rw [mark_eq hz he1 h1 he2, hm] at h2
      exact Bool.false_ne_true h2
  refine ⟨σ, P, fun e he => ?_, funext fun a => ext_getD (by rw [length_st, hlen]) fun j hj => ?_⟩
  · obtain ⟨he1, a', h1, h2⟩ := Finset.mem_filter.1 he
    have he1' := Finset.mem_range.1 he1
    refine Finset.mem_filter.2 ⟨he1, vio_iff.2 fun l hl => ?_⟩
    have hlt := lit_lt hw he1' hl
    have ht : tchB g n Ls (l.1 / qv g n) e = true := tchB_iff.2 ⟨l, hl, rfl⟩
    have hm : mark g n Ls (l.1 / qv g n) (z ⟨l.1 / qv g n, div_qv_lt hg hlt⟩) e = true := by
      rw [← h2]
      exact mark_eq hz he1' (a := ⟨l.1 / qv g n, div_qv_lt hg hlt⟩) ht h1
    have hb := (base_iff.1 (hz.1 ⟨l.1 / qv g n, div_qv_lt hg hlt⟩)).2 e (mem_tch.2 ⟨he1', ht⟩)
    rcases hb with hb | hb
    · rw [hm] at hb
      exact absurd hb (by simp)
    · rcases hb l hl with h | h
      · exact absurd rfl h
      · rw [ext_of_lt hlt]
        exact h
  · rw [length_st] at hj
    by_cases hjq : j < qv g n
    · rw [getD_st_lt _ _ _ hjq]
      by_cases hx : a.val * qv g n + j < n
      · rw [ext_of_lt hx]
        have e1 : (a.val * qv g n + j) / qv g n = a.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hjq, Nat.zero_add]
        have e2 : (a.val * qv g n + j) % qv g n = j := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjq]
        show (z ⟨(a.val * qv g n + j) / qv g n, _⟩).getD ((a.val * qv g n + j) % qv g n) false = _
        have e3 : (⟨(a.val * qv g n + j) / qv g n, div_qv_lt hg hx⟩ : Fin g) = a := Fin.ext e1
        rw [e3, e2]
      · rw [ext_of_le (not_lt.1 hx)]
        exact (((base_iff.1 (hz.1 a)).1 j hjq).resolve_left hx).symm
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjq)
      have ht : t < (tch g n Ls a).length := by omega
      rw [getD_st_ge _ _ _ ht, key a _ (List.getElem_mem ht), mark_getElem _ _ ht]
end PaddedDescent.F.Mark.Val
