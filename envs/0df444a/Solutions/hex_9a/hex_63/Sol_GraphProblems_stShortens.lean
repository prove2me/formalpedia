-- Prove2me | solution 1 for GraphProblems.stShortens
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:26:42.793147+00:00
-- url     : https://prove2.me/submissions/cac57e1a-5076-4b23-a355-1212f193a271

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b8.hex_19.Def_GraphProblems_Interfaces
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_98.hex_ea.Def_GraphProblems_DomTree
import Theorems.hex_2d.hex_c1.Thm_GraphProblems_DomTree_cntS_step
import Theorems.hex_03.hex_bd.Thm_GraphProblems_DomTree_sum_leaves
import Theorems.hex_5d.hex_92.Thm_GraphProblems_DomTree_inv_bound
import Theorems.hex_ed.hex_84.Thm_GraphProblems_DomTree_inv_root
import Theorems.hex_7a.hex_9b.Thm_GraphProblems_DomTree_inv_step
import Theorems.hex_f7.hex_95.Thm_GraphProblems_DomTree_inv_size
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_1d.hex_b9.Thm_Groundwork_Sparsify_exists_of_mem_leaves
import Theorems.hex_f2.hex_19.Thm_Groundwork_Sparsify_length_leaves_le
import Theorems.hex_5f.hex_04.Thm_Groundwork_Sparsify_stack_bound
import Theorems.hex_ea.hex_0c.Thm_Groundwork_Sparsify_step_eq_none_of_mem_leaves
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
import Theorems.hex_7f.hex_f2.Thm_WidthK_Thresholds_exists_tau
import Theorems.hex_62.hex_72.Thm_WidthK_Thresholds_sum_choose_le_two_rpow
import Theorems.hex_ab.hex_3d.Thm_WidthK_Thresholds_two_le_bsum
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
open GraphProblems
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat Finset DomTree
namespace GraphProblems
theorem _root_.solution : StShortens := by
  intro ε hε
  obtain ⟨w, -, hw4, hw⟩ := WidthK.Thresholds.exists_tau 1 0 hε
  have hw1 : 1 ≤ w := by omega
  refine ⟨w, hw1, fun n s m => ?_⟩
  set L : ℕ := WidthK.bsum w 1 with hL
  have hL2 : 2 ≤ L := WidthK.Thresholds.two_le_bsum w 1
  have hb : ∀ x p t, Inv n s w x p t → p ≤ 2 * n ∧ t ≤ n := inv_bound
  have hs : ∀ x p t l h, Inv n s w x p t → stepD w x = some (l, h) → Inv n s w l (p + 1) t ∧ Inv n s w h (p + 1) (t + w) :=
    inv_step hw1
  have h0 := inv_root n s w m
  refine ⟨?_, fun x hx => ?_, ?_, fun i => ?_⟩
  · have h1 := length_leaves_le hb hs (2 * n) (L * n) (1 * n / w) _ 0 0 h0 (by nlinarith)
      (by have := Nat.lt_mul_div_succ n (show 0 < w by omega); rw [Nat.mul_comm] at this; simpa using this)
    have h2 := WidthK.Thresholds.sum_choose_le_two_rpow hw1 (show 1 ≤ L by omega) (by simpa using hw) n
    exact le_trans (by exact_mod_cast h1) h2
  · have hn := step_eq_none_of_mem_leaves hb hs (2 * n) _ 0 0 h0 (by omega) x hx
    obtain ⟨p', t', hG⟩ := exists_of_mem_leaves hs (2 * n) _ 0 0 h0 x hx
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := inv_size hG
    refine ⟨hn, g1, ?_, by simpa [leafD] using g6⟩
    have hshort : ∀ D ∈ x.2.1, D.length ≤ w := by
      unfold stepD at hn
      have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 hn)
      intro D hD
      simpa using this D hD
    intro B hB
    rcases List.mem_append.1 hB with hB | hB
    · obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hB
      refine ⟨by simpa [posC] using hshort D hD, fun q hq => ?_⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
      exact (g3 D hD).2 u hu
    · exact g5 B hB
  · have h1 := sum_leaves (stepD w) (fun x => cntS n s (leafD x).2.2) (fun x l h e => cntS_step e n s) (2 * n)
      (rootD (List.replicate n (), s, m))
    rw [← h1]
    simp [leafD, rootD, domF]
  · obtain ⟨h1, h2⟩ := stack_bound hb hs _ 0 0 h0 i
    refine ⟨h1, fun x hx => ?_⟩
    obtain ⟨p', t', hG⟩ := h2 x hx
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := inv_size hG
    exact ⟨g1, g2, g3, g4, g5⟩
end GraphProblems
