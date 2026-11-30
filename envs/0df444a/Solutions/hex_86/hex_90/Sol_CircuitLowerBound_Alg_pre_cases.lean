-- Prove2me | solution 1 for CircuitLowerBound.Alg.pre_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:04:52.119229+00:00
-- url     : https://prove2.me/submissions/7c96ec51-7978-4496-9e21-91acec1decc6

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_17.hex_a7.Def_CircuitLowerBound_Alg_Parse
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
import Definitions.hex_89.hex_e0.Def_PaddedDescent_Host
import Mathlib.Tactic
import Definitions.hex_84.hex_12.Def_CircuitLowerBound_Alg_Machine
import Theorems.hex_12.hex_8f.Thm_CircuitLowerBound_Alg_uOf_eq
import Theorems.hex_2b.hex_45.Thm_CircuitLowerBound_Parse_wfB_iff
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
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
open CircuitLowerBound
open ENP Groundwork Turing Parse
open CircuitLowerBound.Alg
variable {F : (MCode × List Unit × ℕ) × List GateD → List Unit × Cnf} {fb : List Unit → Bool}
namespace CircuitLowerBound.Alg
theorem _root_.solution (F : (MCode × List Unit × ℕ) × List GateD → List Unit × Cnf) (fb : List Unit → Bool) (x : List Bool) :
    (pos (ones x) < top (nu (ones x)) ∧ Fits (codeOf (nu (ones x))) (ones x) (next (ones x)) ∧ WF (ones x) (decC (rest x)) ∧
        pre F fb x = F ((codeOf (nu (ones x)), List.replicate (ones x) (), next (ones x)), decC (rest x))) ∨
    (pos (ones x) < top (nu (ones x)) ∧ Fits (codeOf (nu (ones x))) (ones x) (next (ones x)) ∧ ¬WF (ones x) (decC (rest x)) ∧ pre F fb x = ([], [])) ∨
    (pos (ones x) < top (nu (ones x)) ∧ ¬Fits (codeOf (nu (ones x))) (ones x) (next (ones x)) ∧ pre F fb x = ([], [[]])) ∨
    (pos (ones x) = top (nu (ones x)) ∧ fb (List.replicate (ones x) ()) = true ∧ pre F fb x = ([], [])) ∨
    (pos (ones x) = top (nu (ones x)) ∧ fb (List.replicate (ones x) ()) = false ∧ pre F fb x = ([], [[]])) ∨
    (top (nu (ones x)) < pos (ones x) ∧ pre F fb x = ([], [[]])) := by
  unfold pre preG
  rw [uOf_eq]
  simp only [List.length_replicate]
  rcases lt_trichotomy (pos (ones x)) (top (nu (ones x))) with h | h | h
  · by_cases h2 : Fits (codeOf (nu (ones x))) (ones x) (next (ones x))
    · by_cases h3 : WF (ones x) (decC (rest x))
      · exact Or.inl ⟨h, h2, h3, by simp [h, h2, (wfB_iff _ _).2 h3]⟩
      · have h4 : wfB (ones x) (decC (rest x)) = false := by
          rw [← Bool.not_eq_true, wfB_iff]
          exact h3
        exact Or.inr (Or.inl ⟨h, h2, h3, by simp [h, h2, h4]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h2, by simp [h, h2]⟩))
  · cases h5 : fb (List.replicate (ones x) ())
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl, by simp [h]⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl, by simp [h]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by simp [not_lt.2 h.le, h.ne']⟩))))
end CircuitLowerBound.Alg
