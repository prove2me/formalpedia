-- Prove2me | solution 1 for Value.stCliqueValueOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T02:46:56.485391+00:00
-- url     : https://prove2.me/submissions/340acba3-ab1b-41b4-b84f-1120fd9835c3

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a8.hex_ed.Def_Value_Words
import Definitions.hex_e1.hex_d2.Def_Value_Clique
import Theorems.hex_c7.hex_3d.Thm_Eight_SecNetworks_star_mem
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
import Theorems.hex_72.hex_8e.Thm_Groundwork_Stepped_Runs_unique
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
import Theorems.hex_2f.hex_29.Thm_Groundwork_mem_tuples
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
import Theorems.hex_6b.hex_d0.Thm_Groundwork_pr_of_lt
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
import Theorems.hex_8c.hex_ba.Thm_Value_star_swap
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
open Value
open Groundwork Groundwork.Prog Finset Eight.SecNetworks
namespace Value
theorem _root_.solution : StCliqueValueOf := by
  intro h1 h2 h3 K lam W
  classical
  obtain ⟨hA, hB⟩ := h3 K lam
  rw [h1 K lam (tablesOn lam W), ← Finset.sum_filter_of_ne (p := CopiesAgree lam) fun z _ hne => by_contra fun hn => hne ((h2 K lam (tablesOn lam W) z).1 hn)]
  symm
  have hag : ∀ (Λ : Fin K × Fin K → List Bool) (z : Fin K → List Bool), (∀ w w' : Fin K, w' ≠ w → copyAt lam w w' (z w) = star Λ w w') → CopiesAgree lam z := by
    intro Λ z hz p hp
    have hlt : p.1 < p.2 := (mem_filter.1 hp).2
    rw [hz p.1 p.2 hlt.ne', hz p.2 p.1 hlt.ne, star_swap]
  refine Finset.sum_bij (fun Λ hΛ => (hA Λ hΛ).exists.choose) ?_ ?_ ?_ ?_
  · intro Λ hΛ
    have hs := (hA Λ hΛ).exists.choose_spec
    exact mem_filter.2 ⟨hs.1, hag Λ _ hs.2⟩
  · intro Λ₁ h₁ Λ₂ h₂ e
    have hs₁ := (hA Λ₁ h₁).exists.choose_spec
    have hs₂ := (hA Λ₂ h₂).exists.choose_spec
    rw [e] at hs₁
    funext p
    by_cases hp : p.1 < p.2
    · have e₁ := (hs₁.2 p.1 p.2 hp.ne').symm.trans (hs₂.2 p.1 p.2 hp.ne')
      change Λ₁ (pr p.1 p.2) = Λ₂ (pr p.1 p.2) at e₁
      rw [(pr_of_lt hp).1] at e₁
      exact e₁
    · rw [((mem_tuples _ _ _ _).1 h₁ p).2 hp, ((mem_tuples _ _ _ _).1 h₂ p).2 hp]
  · intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    obtain ⟨Λ, hΛ, hrel⟩ := hB z hz1 hz2
    exact ⟨Λ, hΛ, (hA Λ hΛ).unique (hA Λ hΛ).exists.choose_spec ⟨hz1, hrel⟩⟩
  · intro Λ hΛ
    have hs := (hA Λ hΛ).exists.choose_spec
    rw [(h2 K lam (tablesOn lam W) _).2 (hag Λ _ hs.2)]
    refine Finset.prod_congr rfl fun w _ => ?_
    unfold tablesOn
    congr 1
    funext w'
    by_cases hw : w' = w
    · rw [if_pos hw, hw]
      exact ((mem_tuples _ _ _ _).1 (star_mem hΛ w) w).2 (by simp)
    · rw [if_neg hw, hs.2 w w' hw]
end Value
