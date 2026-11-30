-- Prove2me | solution 1 for Groundwork.Prog.Count.sized_wordNet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T17:28:12.736301+00:00
-- url     : https://prove2.me/submissions/40d8293a-fe53-4647-9181-c6e51ab1a534

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_59.hex_95.Def_StepMachines_Prog_Spec
import Definitions.hex_5e.hex_7b.Def_StepMachines_Math_SatNet
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Theorems.hex_6d.hex_aa.Thm_P2M_Groundwork_Prog_Count_wordNet___lt_709805682ec2
import Theorems.hex_2b.hex_0b.Thm_Groundwork_Prog_Count_wordNet_c
import Theorems.hex_2e.hex_60.Thm_Groundwork_Prog_Count_le_mul_mu
import Theorems.hex_54.hex_a2.Thm_Groundwork_Prog_Count_abs_boole_le
import Theorems.hex_43.hex_3d.Thm_Groundwork_Prog_Count_lab_wordNet
import Theorems.hex_92.hex_46.Thm_Groundwork_SatNet_sized_net
import Theorems.hex_69.hex_a4.Thm_Groundwork_card_words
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
import Theorems.hex_8e.hex_da.Thm_P2M_Groundwork_Network___comm_f75ed8fe8218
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
open Groundwork Groundwork.Prog
open Finset SatNet
open Groundwork.Prog.Count
variable {g μ k : ℕ} {φ : Fml}
namespace Groundwork.Prog.Count
theorem _root_.solution (hg : 0 < g) (B : ℕ) : (wordNet g k φ).Sized (2 * k * mu g φ) B where
  card_S a := by
    simp only [wordNet, card_words]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_assoc, Nat.mul_comm k]; omega)
  abs_W a z := by
    simp only [wordNet, wF]
    exact (abs_boole_le _).trans (one_le_pow₀ (by norm_num))
  c_symm a b := by simp only [wordNet, capF, min_comm, max_comm]
  sum_c a := by
    rw [Finset.sum_congr rfl fun b _ => wordNet_c hg (le_mul_mu hg φ) a b]
    exact (sized_net (φ := φ) (g := g) (μ := mu g φ) (k := k) B).sum_c a
  card_lab a b _ := by
    rw [lab_wordNet, card_words]
    rfl
  abs_f a b z θ := by
    have h1 : (1 : ℤ) ≤ 2 ^ B := one_le_pow₀ (by norm_num)
    simp only [wordNet, fF]
    split_ifs <;> simp [h1]
  abs_Ψ a b z z' hab := by
    rcases lt_or_gt_of_ne hab with h | h
    · rw [wordNet_Ψ_lt h]; exact (abs_boole_le _).trans (one_le_pow₀ (by norm_num))
    · rw [Network.Ψ_comm, wordNet_Ψ_lt h]; exact (abs_boole_le _).trans (one_le_pow₀ (by norm_num))
end Groundwork.Prog.Count
