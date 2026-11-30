-- Prove2me | solution 1 for CircuitLowerBound.Clause.timeG_eqs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:35:30.004489+00:00
-- url     : https://prove2.me/submissions/587f3b5a-b108-4ff9-93e4-b56b11d5d0a1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_54.hex_f4.Def_CircuitLowerBound_Circ_Blocks
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_c2.hex_c4.Def_ToTuring_Poly_Words
import Mathlib.Tactic
import Definitions.hex_81.hex_5b.Def_CircuitLowerBound_Circ_Clause
import Theorems.hex_d6.hex_ba.Thm_CircuitLowerBound_Blocks_gval_and
import Theorems.hex_a1.hex_78.Thm_CircuitLowerBound_Blocks_gval_andN
import Theorems.hex_43.hex_57.Thm_CircuitLowerBound_Blocks_gval_or
import Theorems.hex_9a.hex_d4.Thm_CircuitLowerBound_Blocks_gval_xor
import Theorems.hex_05.hex_9f.Thm_CircuitLowerBound_Blocks_length_flatMap_const
import Theorems.hex_68.hex_c0.Thm_CircuitLowerBound_Blocks_obeys_append
import Theorems.hex_9a.hex_a8.Thm_CircuitLowerBound_Blocks_obeys_flatMap
import Theorems.hex_62.hex_e5.Thm_Groundwork_PolyT_flatMap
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
attribute [local fun_prop] Groundwork.PolyT.flatMap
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
section
open CircuitLowerBound CircuitLowerBound.Clause
open ENP Groundwork CircuitLowerBound.Blocks
namespace CircuitLowerBound.Clause
theorem _root_.solution {v : ℕ → Bool} {bq bt a m0 m1 : ℕ} (h : Obeys v a (timeG bq bt a m0 m1)) :
    v a = (v m0 ^^ v m1) ∧ v (a + 1) = (v m1 && !v m0) ∧ v (a + 2) = (v m0 && v m1) ∧
    (∀ i < bt, v (a + 3 + 3 * i) = (v a && v (bq + i)) ∧ v (a + 3 + 3 * i + 1) = (v (a + 3 + 3 * i) ^^ v (cinT a i)) ∧
      v (a + 3 + 3 * i + 2) = (v (a + 3 + 3 * i) && v (cinT a i))) ∧
    v (a + 3 + 3 * bt) = (v (cinT a bt) || v (a + 2)) := by
  rw [timeG, obeys_append, obeys_append, obeys_flatMap v _ (k := 3) (timeBit bq a) (fun _ => rfl) bt] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hl : a + ([(opXor, m0, m1), (opAndN, m1, m0), (opAnd, m0, m1)] ++ (List.range bt).flatMap (timeBit bq a)).length = a + 3 + 3 * bt := by
    rw [List.length_append, length_flatMap_const (k := 3) (timeBit bq a) (fun _ => rfl) bt]
    simp only [List.length_cons, List.length_nil]
    omega
  rw [hl] at h3
  simp only [Obeys, gval_xor, gval_andN, gval_and, gval_or, and_true] at h1 h3
  refine ⟨h1.1, h1.2.1, h1.2.2, fun i hi => ?_, h3⟩
  have h4 := h2 i hi
  simp only [timeBit, Obeys, gval_xor, gval_and, and_true, List.length_cons, List.length_nil] at h4
  exact ⟨h4.1, h4.2.1, h4.2.2⟩
end CircuitLowerBound.Clause
