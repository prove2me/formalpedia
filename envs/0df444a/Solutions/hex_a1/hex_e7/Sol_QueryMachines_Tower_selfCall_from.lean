-- Prove2me | solution 1 for QueryMachines.Tower.selfCall_from
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:39:00.780793+00:00
-- url     : https://prove2.me/submissions/b998976c-eb71-454f-9f3e-673ea2387b8a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_72.hex_f5.Def_Tower_Defs
import Definitions.hex_fe.hex_27.Def_Tower_Kernel
import Definitions.hex_a5.hex_28.Def_Tower_Runs
import Theorems.hex_bd.hex_ba.Thm_QueryMachines_Tower_rout_none
import Theorems.hex_db.hex_37.Thm_QueryMachines_Tower_rask_halted
import Theorems.hex_5e.hex_4b.Thm_QueryMachines_Tower_rask_none
import Theorems.hex_3c.hex_cb.Thm_QueryMachines_Tower_rask_call
import Theorems.hex_15.hex_54.Thm_QueryMachines_Tower_rask_query
import Theorems.hex_2e.hex_70.Thm_QueryMachines_Tower_rstep_step
import Theorems.hex_60.hex_15.Thm_QueryMachines_Tower_rstep_call
import Theorems.hex_6c.hex_4c.Thm_QueryMachines_Tower_rstep_pop
import Theorems.hex_f1.hex_49.Thm_QueryMachines_Tower_size_stack
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_42.hex_5c.Thm_Groundwork_PolyT_elim
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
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
import Theorems.hex_bd.hex_86.Thm_QueryMachines_QueryMachine_close_subst
import Theorems.hex_47.hex_bb.Thm_QueryMachines_Tower_wfMono
import Theorems.hex_3b.hex_1e.Thm_QueryMachines_Tower_wfQuery
import Theorems.hex_7c.hex_43.Thm_QueryMachines_Tower_wfStep
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.sum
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
attribute [local simp] QueryMachines.QueryMachine.close_subst



set_option autoImplicit false
section
section
open QueryMachines QueryMachines.Tower
open Groundwork
variable {Q A α β : Type} (M : QueryMachine (Q ⊕ α) (A ⊕ β) α β)
namespace QueryMachines.Tower
theorem _root_.solution (O : Q → Option A) (w : Q → ℕ) (Good : α → Prop) (val : α → β) (dep T : α → ℕ) (S : ℕ)
    (H : ∀ a, Good a → M.Within (callOracle O Good val dep a) (Sum.elim w fun a' => T a' + 2) a (T a) S (val a)) :
    ∀ (n : ℕ) (a : α), dep a = n → Good a → ∀ (s : M.σ) (own : ℕ) (L : List (Q ⊕ α)), M.Reaches (callOracle O Good val dep a) S (val a) s own L →
    ∀ (K : List M.σ) (S' tk : ℕ) (b : β), size K + (dep a + 1) * (S + 1) ≤ S' →
      (∀ sh : M.σ, M.out sh = some (val a) → size sh ≤ S → (selfCall M).WithinFrom O w (sh :: K : List M.σ) tk S' b) →
      (selfCall M).WithinFrom O w (s :: K : List M.σ) (own + (L.map (Sum.elim w fun a' => T a' + 2)).sum + tk) S' b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro a hn hG s own L hr K S' tk b hS hc
  have hmul : (dep a + 1) * (S + 1) = dep a * (S + 1) + (S + 1) := Nat.succ_mul _ _
  have hsz : ∀ s : M.σ, size s ≤ S → size (s :: K : List M.σ) ≤ S' := fun s hs => by rw [size_stack]; omega
  induction hr with
  | halt h1 h2 => exact wfMono (hc _ h1 h2) (by omega) le_rfl
  | @step s own L h1 h2 h3 _ ih =>
    have h := wfStep (M := selfCall M) (s := (s :: K : List M.σ)) (O := O) (w := w) (rout_none M K h1) (rask_none M K h1 h2) (hsz _ h3)
      (by rw [show (selfCall M).step (s :: K : List M.σ) = (M.step s :: K : List M.σ) from rstep_step M K h1 h2]; exact ih)
    exact wfMono h (by omega) le_rfl
  | @query s own L x v h1 h2 h3 h4 _ ih =>
    rcases x with q | a'
    · obtain ⟨v0, hv0, rfl⟩ : ∃ v0, O q = some v0 ∧ Sum.inl v0 = v := by simpa [callOracle] using h3
      have h := wfQuery (M := selfCall M) (s := (s :: K : List M.σ)) (O := O) (w := w) (rout_none M K h1) (rask_query M K h1 h2) hv0 (hsz _ h4) ih
      refine wfMono h ?_ le_rfl
      simp only [List.map_cons, List.sum_cons, Sum.elim_inl]; omega
    · obtain ⟨⟨hG', hd⟩, rfl⟩ : (Good a' ∧ dep a' < dep a) ∧ Sum.inr (val a') = v := by
        simpa [callOracle] using h3
      obtain ⟨own', L', hr', hc'⟩ := H a' hG'
      have hle : (dep a' + 1) * (S + 1) ≤ dep a * (S + 1) := Nat.mul_le_mul_right _ hd
      have hsz2 : ∀ sh : M.σ, size sh ≤ S → size (sh :: s :: K : List M.σ) ≤ S' := fun sh hs => by
        have : S + 1 ≤ (dep a' + 1) * (S + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        rw [size_stack, size_stack]; omega
      have hcall := IH (dep a') (hn ▸ hd) a' rfl hG' _ own' L' hr' (s :: K) S' (own + (L.map (Sum.elim w fun a' => T a' + 2)).sum + tk + 1) b
        (by rw [size_stack]; omega)
        (fun sh g1 g2 => wfStep (M := selfCall M) (s := (sh :: s :: K : List M.σ)) rfl (rask_halted M (s :: K) g1) (hsz2 _ g2)
          (by rw [show (selfCall M).step (sh :: s :: K : List M.σ) = (M.resume s (Sum.inr (val a')) :: K : List M.σ) from rstep_pop M K g1]; exact ih))
      have h := wfStep (M := selfCall M) (s := (s :: K : List M.σ)) (O := O) (w := w) (rout_none M K h1) (rask_call M K h1 h2) (hsz _ h4)
        (by rw [show (selfCall M).step (s :: K : List M.σ) = (M.init a' :: s :: K : List M.σ) from rstep_call M K h1 h2]; exact hcall)
      refine wfMono h ?_ le_rfl
      simp only [List.map_cons, List.sum_cons, Sum.elim_inr]; omega
end QueryMachines.Tower
