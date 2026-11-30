-- Prove2me | solution 1 for Eight.card_first_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T21:52:45.490207+00:00
-- url     : https://prove2.me/submissions/c5872b2e-e108-424f-80a4-21b13a502a54

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3c.hex_0a.Def_Eight_SecProof_NetworkDefs
import Definitions.hex_55.hex_ce.Def_SingleBitPieces_SecProof_Cost
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Mathlib.Tactic
import Definitions.hex_e3.hex_df.Def_Eight_SecProof_Network
import Theorems.hex_f0.hex_5f.Thm_Eight_mem_occurring
import Theorems.hex_fa.hex_b2.Thm_Eight_mem_occurrencesOf
import Theorems.hex_3c.hex_05.Thm_Eight_exists_link_of_earlier
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_5a.hex_ac.Thm_Groundwork_SatNet_exists_slot
import Theorems.hex_99.hex_5b.Thm_Groundwork_SatNet_idx_injective
import Theorems.hex_f3.hex_b0.Thm_Groundwork_SatNet_lit_mem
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
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.length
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
open Eight
open Finset Groundwork Groundwork.Prog Groundwork.SatNet Paper
variable {Φ : Formula} {g μ k : ℕ}
namespace Eight
theorem _root_.solution (hk : ∀ C ∈ Φ, C.length ≤ k) (hm : Φ.length ≤ g * μ) : #{q ∈ occurrencesOf Φ g μ k | ¬ ∃ p, Link Φ p q} = #(occurring Φ) := by
  have hlab : ∀ q ∈ occurrencesOf Φ g μ k, ∃ l, lit Φ q = some l ∧ lab Φ q = some l.1 := by
    intro q hq
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 (mem_occurrencesOf.1 hq)
    exact ⟨l, hl, by simp [lab, hl]⟩
  refine Finset.card_bij (fun q _ => (lab Φ q).getD 0) ?_ ?_ ?_
  · intro q hq
    obtain ⟨l, hl, hv⟩ := hlab q (Finset.mem_filter.1 hq).1
    obtain ⟨C, hC, hlC⟩ := lit_mem hl
    simp only [hv, Option.getD_some]
    exact mem_occurring.2 ⟨C, hC, l, hlC, rfl⟩
  · intro q hq q' hq' e
    obtain ⟨l, -, hv⟩ := hlab q (Finset.mem_filter.1 hq).1
    obtain ⟨l', -, hv'⟩ := hlab q' (Finset.mem_filter.1 hq').1
    simp only [hv, hv', Option.getD_some] at e
    have hqq : lab Φ q = lab Φ q' := by rw [hv, hv', e]
    rcases lt_trichotomy (idx q) (idx q') with h | h | h
    · exact absurd (exists_link_of_earlier h hqq (by simp [hv'])) (Finset.mem_filter.1 hq').2
    · exact idx_injective h
    · exact absurd (exists_link_of_earlier h hqq.symm (by simp [hv])) (Finset.mem_filter.1 hq).2
  · intro v hv
    obtain ⟨C, hC, l, hl, rfl⟩ := mem_occurring.1 hv
    obtain ⟨p₀, hp₀⟩ := exists_slot (g := g) (μ := μ) hk hm hC hl
    obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image ({r : Slot g μ k | lab Φ r = some l.1} : Finset (Slot g μ k)) idx
      ⟨p₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [lab, hp₀]; rfl⟩⟩
    have hq' : lab Φ q = some l.1 := by simpa using hq
    refine ⟨q, Finset.mem_filter.2 ⟨mem_occurrencesOf.2 fun h => ?_, ?_⟩, by simp [hq']⟩
    · simp [lab, h] at hq'
    · rintro ⟨p, hp⟩
      have := hmin p (by simp [hp.2.2.1, hq'])
      have := hp.1
      omega
end Eight
