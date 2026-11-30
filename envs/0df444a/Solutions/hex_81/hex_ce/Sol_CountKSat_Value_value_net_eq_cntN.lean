-- Prove2me | solution 1 for CountKSat.Value.value_net_eq_cntN
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T21:05:51.144727+00:00
-- url     : https://prove2.me/submissions/d700295f-f3da-475c-aa7d-e833c1aa23de

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4b.hex_54.Def_CountKSat_Interfaces
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Definitions.hex_24.hex_d8.Def_CountKSat_Value
import Theorems.hex_83.hex_43.Thm_CountKSat_Value_ext_val
import Theorems.hex_a9.hex_c2.Thm_CountKSat_Value_ext_of_le
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_19.hex_2e.Thm_Groundwork_SatNet_exists_model
import Theorems.hex_e0.hex_01.Thm_Groundwork_SatNet_good_toState
import Theorems.hex_b2.hex_f4.Thm_Groundwork_SatNet_toState_inj
import Theorems.hex_4c.hex_9d.Thm_Groundwork_SatNet_value_eq_card_good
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
attribute [local fun_prop] Groundwork.PolyT.all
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
open CountKSat
open Finset Groundwork Groundwork.Prog Groundwork.SatNet
open CountKSat.Value
namespace CountKSat.Value
theorem _root_.solution {g μ k n : ℕ} {x : Fml} (hk : ∀ C ∈ x, C.length ≤ k) (hm : x.length ≤ g * μ)
    (hlt : ∀ C ∈ x, ∀ l ∈ C, l.1 < n) (hocc : ∀ i < n, ∃ C ∈ x, ∃ l ∈ C, l.1 = i) :
    (net x g μ k).value = cntN n x := by
  rw [value_eq_card_good]
  congr 1
  symm
  have hmod : ∀ a : Fin n → Bool, (∀ C ∈ x, ∃ l ∈ C, ext a l.1 = l.2) → IsModel x (ext a) := by
    intro a ha
    refine ⟨ha, fun v hv => ?_⟩
    by_cases h : v < n
    · obtain ⟨C, hC, l, hl, rfl⟩ := hocc v h
      exact absurd rfl (hv C hC l hl)
    · exact ext_of_le a (Nat.not_lt.1 h)
  refine Finset.card_bij (fun a _ => toState x (ext a)) ?_ ?_ ?_
  · intro a ha
    simpa using good_toState hk (hmod a (Finset.mem_filter.1 ha).2)
  · intro a ha a' ha' h
    have := toState_inj hk hm (hmod a (Finset.mem_filter.1 ha).2) (hmod a' (Finset.mem_filter.1 ha').2) h
    funext i
    have h2 := congrFun this i.val
    rwa [ext_val, ext_val] at h2
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := exists_model hm (Finset.mem_filter.1 hz).2
    have he : ext (fun i : Fin n => a i.val) = a := by
      funext v
      by_cases h : v < n
      · exact ext_val (fun i : Fin n => a i.val) ⟨v, h⟩
      · rw [ext_of_le _ (Nat.not_lt.1 h)]
        exact (ha.2 v fun C hC l hl e => h (e ▸ hlt C hC l hl)).symm
    exact ⟨fun i => a i.val, by simpa [he] using ha.1, by rw [he]⟩
end CountKSat.Value
