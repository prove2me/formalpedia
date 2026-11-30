-- Prove2me | solution 1 for PaddedDescent.F.Mark.layersE_eq_layersM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:20:49.45592+00:00
-- url     : https://prove2.me/submissions/ef3f21b1-ad4b-4a81-a397-a8aedfba4516

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_5e.hex_46.Def_PaddedDescent_F_MarkSums
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Definitions.hex_2d.hex_24.Def_PaddedDescent_F_MarkLayers
import Theorems.hex_7d.hex_77.Thm_PaddedDescent_F_Mark_Layers_drop_eq_cons
import Theorems.hex_ad.hex_12.Thm_PaddedDescent_F_Mark_Layers_getLastD_drop
import Theorems.hex_53.hex_ed.Thm_PaddedDescent_F_Mark_Layers_flatten_drop_sublist
import Theorems.hex_6a.hex_09.Thm_PaddedDescent_F_Mark_Inv_good
import Theorems.hex_3d.hex_40.Thm_PaddedDescent_F_Mark_Inv_good_trial
import Theorems.hex_73.hex_ca.Thm_PaddedDescent_F_Mark_layersM_append
import Theorems.hex_58.hex_e7.Thm_PaddedDescent_F_Mark_length_layersM
import Theorems.hex_7d.hex_41.Thm_PaddedDescent_F_Mark_layersM_ne_nil
import Theorems.hex_a0.hex_f4.Thm_PaddedDescent_F_Mark_inv_layersM
import Theorems.hex_c3.hex_31.Thm_PaddedDescent_F_Mark_last_layersM_le
import Theorems.hex_b6.hex_1f.Thm_PaddedDescent_F_Mark_placeE_eq_placeM
import Theorems.hex_7e.hex_69.Thm_PaddedDescent_F_Mark_perm_flatten_layersM
import Theorems.hex_03.hex_e7.Thm_PaddedDescent_F_Mark_layersE_append
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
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
import Theorems.hex_85.hex_8d.Thm_Sat3_Is3CNF_length_le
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
open PaddedDescent PaddedDescent.F PaddedDescent.F.Mark
open Finset Groundwork.Prog
open Layers
namespace PaddedDescent.F.Mark
theorem _root_.solution {n w R : ℕ} {ev : List Fml → ℤ} {ψ : Fml} (hw : n + 2 ≤ w) (hR : 2 ^ R * ψ.length + 5 * 3 ^ R ≤ 3 ^ R * w)
    (hev : ∀ Ls, Asked n w R ψ Ls → ev Ls = trunc n w Ls) : ∀ ψ' : Fml, ψ' <+: ψ → layersE ev w R ψ' = layersM n w R ψ' := by
  intro ψ'
  induction ψ' using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton ψ' C ih =>
    intro hp
    have hp' : ψ' <+: ψ := (List.prefix_append ψ' [C]).trans hp
    have hlen : ψ'.length ≤ ψ.length := hp'.length_le
    have hR' : 2 ^ R * ψ'.length + 5 * 3 ^ R ≤ 3 ^ R * w := le_trans (by gcongr) hR
    have hI := inv_layersM hw R ψ'
    have hl := last_layersM_le hw hR'
    rw [layersE_append, ih hp', layersM_append]
    refine placeE_eq_placeM C (layersM_ne_nil n w R ψ') hI hl fun i hi => ?_
    have hL := length_layersM n w R ψ'
    have hd := drop_eq_cons (show i < (layersM n w R ψ').length by omega)
    have hd' := drop_eq_cons hi
    have hIi : Inv n w ((layersM n w R ψ').getD i [] :: (layersM n w R ψ').getD (i + 1) [] :: (layersM n w R ψ').drop (i + 1 + 1)) := by
      rw [← hd', ← hd]; exact hI.drop i
    have hli : (((layersM n w R ψ').getD i [] :: (layersM n w R ψ').getD (i + 1) [] :: (layersM n w R ψ').drop (i + 1 + 1)).getLastD []).length ≤ w := by
      rw [← hd', ← hd, getLastD_drop (by omega)]; exact hl
    have hsub : ((layersM n w R ψ').drop i).flatten.Subperm ψ' :=
      (flatten_drop_sublist _ i).subperm.trans (perm_flatten_layersM n w R ψ').subperm
    constructor
    · refine hev _ ⟨?_, ?_, hsub.trans hp'.sublist.subperm⟩
      · rw [hd, hd']; exact hIi.good hli
      · rw [List.length_drop]; omega
    · refine hev _ ⟨?_, ?_, ?_⟩
      · rw [hd']; exact hIi.good_trial C hli
      · rw [List.length_cons, List.length_drop]; omega
      · have h1 : ((C :: (layersM n w R ψ').getD i []) :: (layersM n w R ψ').drop (i + 1)).flatten = C :: ((layersM n w R ψ').drop i).flatten := by
          rw [hd]; simp
        rw [h1]
        exact ((List.subperm_cons C).2 hsub).trans ((List.perm_append_singleton C ψ').symm.subperm.trans hp.sublist.subperm)
end PaddedDescent.F.Mark
