-- Prove2me | solution 1 for VariableBound.Fld.fam_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:53:13.964033+00:00
-- url     : https://prove2.me/submissions/5a8a6fff-d369-4e67-8f17-7053f4945b55

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f9.hex_ae.Def_VariableBound_Field_Search
import Mathlib.Data.ZMod.Basic
import Definitions.hex_14.hex_0e.Def_VariableBound_Field_Family
import Theorems.hex_18.hex_82.Thm_VariableBound_Fld_decQ_inj
import Theorems.hex_e0.hex_56.Thm_VariableBound_Fld_decQ_surj
import Theorems.hex_a2.hex_8c.Thm_VariableBound_Fld_setD_gamW
import Theorems.hex_3c.hex_b3.Thm_VariableBound_Fld_length_gamW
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
import Theorems.hex_49.hex_21.Thm_VariableBound_Fld_gamW_lt
import Theorems.hex_18.hex_6d.Thm_VariableBound_Fld_gamW_nodup
import Theorems.hex_69.hex_d1.Thm_VariableBound_Fld_gamW_sorted
import Theorems.hex_06.hex_88.Thm_VariableBound_Fld_isFamily_list
import Theorems.hex_d5.hex_17.Thm_VariableBound_Fld_nodup_quad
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
open VariableBound VariableBound.Fld
open Groundwork Finset Polynomial
attribute [local instance] fintypeFW
namespace VariableBound.Fld
theorem _root_.solution (h14 : AppVariables.LemFamily) (m a : ℕ) (g : List Bool) (ha : 1 ≤ a) (hm : 2 ^ a ≤ m) (hs1 : 16 * m ≤ 2 ^ g.length) (hs2 : 2 ^ g.length < 32 * m)
    (hirr : Irreducible (modP g)) (Lst : List (List ℕ))
    (hLst : Lst = ((wordsL g.length ×ˢ wordsL g.length ×ˢ wordsL g.length ×ˢ wordsL g.length).filter fun u =>
      decide (2 ^ a * (gamW m a g u).length ≤ 16 * m)).map (gamW m a g)) :
    Lst ≠ [] ∧ Lst.length < (32 * m) ^ 4 ∧ (∀ l ∈ Lst, l.Pairwise (· < ·) ∧ l.Nodup ∧ ∀ E ∈ l, E < m) ∧
    AppVariables.IsFamily (2 ^ a) (Finset.univ : Finset (Fin Lst.length)) fun i => setD m (Lst.get i) := by
  subst hLst
  have : Fact (Irreducible (modP g)) := ⟨hirr⟩
  have hm1 : 1 ≤ m := Nat.one_le_two_pow.trans hm
  have hg : 1 ≤ g.length := by
    by_contra h
    have h0 : g.length = 0 := by omega
    rw [h0] at hs1
    omega
  have hm2 : m ≤ 2 ^ g.length := by omega
  obtain ⟨hpos, hcard, hfam⟩ := h14 (FW g) m g.length a (bitsW g) (thetaW g m hm2) ha hm hs1 hs2
  have key := isFamily_list (AppVariables.Om (bitsW g) (thetaW g m hm2) a) (AppVariables.Gam (bitsW g) (thetaW g m hm2) a)
    ((wordsL g.length ×ˢ wordsL g.length ×ˢ wordsL g.length ×ˢ wordsL g.length).filter fun u => decide (2 ^ a * (gamW m a g u).length ≤ 16 * m))
    (decQ g) (gamW m a g) ((nodup_quad g.length).filter _)
    (fun u hu u' hu' h => decQ_inj g (List.mem_of_mem_filter hu) (List.mem_of_mem_filter hu') h)
    (fun w => by
      simp only [AppVariables.Om, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hw
        obtain ⟨u, hu, rfl⟩ := decQ_surj g w
        exact ⟨u, ⟨hu, by rw [length_gamW g hg m a hm2 hu]; exact hw⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hw⟩, rfl⟩
        rw [← length_gamW g hg m a hm2 hu]; exact hw)
    (fun u hu => setD_gamW g hg m a hm2 (List.mem_of_mem_filter hu)) hfam
  refine ⟨?_, by rw [← key.1]; exact hcard, fun l hl => ?_, key.2⟩
  · refine List.ne_nil_of_length_pos ?_
    rw [← key.1]
    exact hpos
  · obtain ⟨u, _, rfl⟩ := List.mem_map.1 hl
    exact ⟨gamW_sorted m a g u, gamW_nodup m a g u, gamW_lt m a g u⟩
end VariableBound.Fld
