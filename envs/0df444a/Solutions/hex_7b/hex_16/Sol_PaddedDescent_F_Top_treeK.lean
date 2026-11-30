-- Prove2me | solution 1 for PaddedDescent.F.Top.treeK
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:45:45.598202+00:00
-- url     : https://prove2.me/submissions/34cb43ff-a4c7-428e-805c-440cb6dd536f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_65.hex_bf.Def_PaddedDescent_F_NSat
import Definitions.hex_78.hex_27.Def_ToTuring_EncLemmas
import Definitions.hex_a5.hex_05.Def_SparsifyWidthK_Step
import Definitions.hex_ed.hex_33.Def_SparsifyWidthK_SetAlg
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Definitions.hex_20.hex_83.Def_SparsifyWidthK_ProgMain
import Definitions.hex_4f.hex_f8.Def_PaddedDescent_F_Top
import Theorems.hex_98.hex_4c.Thm_PaddedDescent_F_Top_len_list_le
import Theorems.hex_51.hex_3d.Thm_PaddedDescent_F_Top_len_fml_le
import Theorems.hex_27.hex_ae.Thm_PaddedDescent_F_Top_prog
import Theorems.hex_59.hex_74.Thm_Groundwork_PolyT_any
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_46.hex_b7.Thm_Groundwork_Sparsify_roundB_iterate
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
attribute [local fun_prop] Groundwork.PolyT.any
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
open PaddedDescent PaddedDescent.F PaddedDescent.F.Top
open Finset Groundwork Groundwork.Prog
open Groundwork.Sparsify (PFml leaves rootP roundB round)
open WidthK (theta bsum leafC)
open WidthK.Prog (stepK)
open PaddedDescent.F.Mark (WfL occ nSat)
namespace PaddedDescent.F.Top
theorem _root_.solution (hLf : StLeaf) {k τ n m : ℕ} (hτ : 1 ≤ τ) (ψ : Fml) (hψl : ψ.length ≤ m)
    (hψne : ∀ C ∈ ψ, C ≠ [] ∧ C.length ≤ k ∧ ∀ l ∈ C, l.1 < n) (test : PFml → Bool)
    (htest : ∀ x : Fml, x.length ≤ (leafC τ k + 2) * n → WfL k n [x] → (∀ v, (occ x v).length ≤ leafC τ k + 2) →
      (test x = true ↔ Fml.Sat x)) :
    (∀ x ∈ leaves (stepK (theta τ) k) (bsum τ k * n) (rootP ψ), stepK (theta τ) k x = none) ∧
    (leaves (stepK (theta τ) k) (bsum τ k * n) (rootP ψ)).length ≤ ∑ j ∈ range (k * n / τ + 1), (bsum τ k * n).choose j ∧
    (∀ i, len ((roundB (stepK (theta τ) k) test)^[i] ([rootP ψ], false)) ≤ stackLen k τ n m) ∧
    ((leaves (stepK (theta τ) k) (bsum τ k * n) (rootP ψ)).any test = true ↔ Fml.Sat ψ) := by
  obtain ⟨t1, t2, t3, t4⟩ := prog τ k n hτ ψ hψne
  obtain ⟨L, hL⟩ : ∃ L, L = leaves (stepK (theta τ) k) (bsum τ k * n) (rootP ψ) := ⟨_, rfl⟩
  rw [← hL] at t1 t2 t3 ⊢
  have hleaf : ∀ x ∈ L, (test x = true ↔ Fml.Sat x) := fun x hx => by
    obtain ⟨l1, l2⟩ := hLf k τ n ψ hτ hψne x (hL ▸ hx)
    refine htest x ((t2 x hx).2.1.trans (Nat.mul_le_mul_right n (by omega))) ?_ fun v => (l2 v).trans (by omega)
    intro y hy C hC
    rw [List.mem_singleton.1 hy] at hC
    exact ⟨l1 C hC, (t2 x hx).2.2 C hC⟩
  refine ⟨fun x hx => (t2 x hx).1, t1, fun i => ?_, ?_⟩
  · obtain ⟨s1, s2⟩ := t4 i
    have e := Sparsify.roundB_iterate (stepK (theta τ) k) test i [rootP ψ] []
    rw [List.any_nil] at e
    rw [e, len_pair, len_bool, stackLen]
    have hf : ∀ x ∈ ((round (stepK (theta τ) k))^[i] ([rootP ψ], [])).1, len x ≤ 2 ^ k * m * (k * (3 * n + 5) + 10) + 2 := fun x hx =>
      len_fml_le ((s2 x hx).1.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hψl)) (s2 x hx).2
    have h := len_list_le s1 hf
    have e4 : 2 ^ k * m * (k * (3 * n + 5) + 10) + 2 + 2 = 2 ^ k * m * (k * (3 * n + 5) + 10) + 4 := rfl
    rw [e4] at h
    omega
  · simp only [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hx'⟩
      obtain ⟨a, ha⟩ := (hleaf x hx).1 hx'
      exact ⟨a, (t3 fun l => a l.1 = l.2).2 ⟨x, hx, ha⟩⟩
    · rintro ⟨a, ha⟩
      obtain ⟨x, hx, h⟩ := (t3 fun l => a l.1 = l.2).1 ha
      exact ⟨x, hx, (hleaf x hx).2 ⟨a, h⟩⟩
end PaddedDescent.F.Top
