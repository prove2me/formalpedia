-- Prove2me | solution 1 for Eight.remaining_factor_query
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T21:50:58.5311+00:00
-- url     : https://prove2.me/submissions/7a11256e-7165-49a5-a0d1-b1c834d3e8d9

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
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_fe.hex_e3.Thm_Groundwork_SatNet_pow_le_two_rpow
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
namespace Eight
theorem _root_.solution (C₁ c g : ℕ) {δ' : ℝ} (hδ' : 0 < δ') : ∃ A : ℕ, ∀ m : ℕ,
    (C₁ : ℝ) * (2 : ℝ) ^ (δ' * g) * ((6 * ((m + g - 1) / g) + 1 : ℕ) : ℝ) ^ C₁ * (c * ((m : ℝ) + 1) ^ c) ≤ A * (2 : ℝ) ^ (δ' * m / 4) := by
  obtain ⟨D, hD⟩ := SatNet.pow_le_two_rpow (C₁ + c) (c := δ' / 4) (by positivity)
  refine ⟨⌈(C₁ : ℝ) * (2 : ℝ) ^ (δ' * g) * 7 ^ C₁ * c * D * (2 : ℝ) ^ (δ' / 4)⌉₊, fun m => ?_⟩
  have hdiv : (m + g - 1) / g ≤ m := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · rw [Nat.div_le_iff_le_mul_add_pred hg]
      have : m ≤ g * m := Nat.le_mul_of_pos_left _ hg
      omega
  have hP : ((6 * ((m + g - 1) / g) + 1 : ℕ) : ℝ) ≤ 7 * ((m : ℝ) + 1) := by
    have : 6 * ((m + g - 1) / g) + 1 ≤ 7 * (m + 1) := by omega
    exact_mod_cast this
  have hpow : ((m : ℝ) + 1) ^ (C₁ + c) ≤ D * ((2 : ℝ) ^ (δ' / 4) * (2 : ℝ) ^ (δ' * m / 4)) := by
    have h := hD (m + 1)
    rw [← Real.rpow_add two_pos]
    have e : δ' / 4 * ((m + 1 : ℕ) : ℝ) = δ' / 4 + δ' * m / 4 := by push_cast; ring
    rw [e] at h
    exact_mod_cast h
  calc (C₁ : ℝ) * (2 : ℝ) ^ (δ' * g) * ((6 * ((m + g - 1) / g) + 1 : ℕ) : ℝ) ^ C₁ * (c * ((m : ℝ) + 1) ^ c)
      ≤ (C₁ : ℝ) * (2 : ℝ) ^ (δ' * g) * (7 * ((m : ℝ) + 1)) ^ C₁ * (c * ((m : ℝ) + 1) ^ c) := by gcongr
    _ = (C₁ : ℝ) * (2 : ℝ) ^ (δ' * g) * 7 ^ C₁ * c * ((m : ℝ) + 1) ^ (C₁ + c) := by rw [mul_pow, pow_add]; ring
    _ ≤ (C₁ : ℝ) * (2 : ℝ) ^ (δ' * g) * 7 ^ C₁ * c * (D * ((2 : ℝ) ^ (δ' / 4) * (2 : ℝ) ^ (δ' * m / 4))) := by gcongr
    _ = (C₁ : ℝ) * (2 : ℝ) ^ (δ' * g) * 7 ^ C₁ * c * D * (2 : ℝ) ^ (δ' / 4) * (2 : ℝ) ^ (δ' * m / 4) := by ring
    _ ≤ _ := by
        gcongr
        exact Nat.le_ceil _
end Eight
