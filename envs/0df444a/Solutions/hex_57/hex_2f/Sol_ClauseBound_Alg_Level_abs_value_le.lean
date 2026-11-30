-- Prove2me | solution 1 for ClauseBound.Alg.Level.abs_value_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T01:51:59.431959+00:00
-- url     : https://prove2.me/submissions/5c732ecc-bb7e-4e75-a96d-db15e19135cc

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_cc.Def_ClauseBound_Alg_Interfaces
import Definitions.hex_60.hex_bf.Def_PaddedDescent_F_RebalG
import Definitions.hex_61.hex_50.Def_PaddedDescent_Col_Good
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_34.hex_d5.Def_PaddedDescent_F_Table
import Definitions.hex_07.hex_7b.Def_ClauseBound_Alg_Level
import Theorems.hex_29.hex_43.Thm_ClauseBound_Alg_Level_card_add_card_pairs_le
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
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
open ClauseBound ClauseBound.Alg ClauseBound.Alg.Level
open Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F Finset
namespace ClauseBound.Alg.Level
theorem _root_.solution {J σ τ : Type} [Fintype J] [LinearOrder J] (N : Network J σ τ) {n P B : ℕ}
    (h : N.Sized P B) (hn : ∀ a, #(N.S a) ≤ 2 ^ n) :
    |N.value| ≤ 2 ^ (Fintype.card J * n + Fintype.card J * Fintype.card J * B) := by
  unfold Network.value
  have hW : ∀ z : J → σ, |∏ a, N.W a (z a)| ≤ (2 ^ B) ^ Fintype.card J := by
    intro z
    rw [Finset.abs_prod]
    calc _ ≤ ∏ _a : J, (2 : ℤ) ^ B := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun a _ => h.abs_W a _
      _ = _ := by rw [Finset.prod_const, card_univ]
  have hΨ : ∀ z : J → σ, |∏ p ∈ pairs J, N.Ψ p.1 p.2 (z p.1) (z p.2)| ≤ (2 ^ B) ^ #(pairs J) := by
    intro z
    rw [Finset.abs_prod]
    calc _ ≤ ∏ _p ∈ pairs J, (2 : ℤ) ^ B := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp =>
          h.abs_Ψ _ _ _ _ (ne_of_lt (by simpa [pairs] using hp))
      _ = ((2 : ℤ) ^ B) ^ #(pairs J) := by rw [Finset.prod_const]
  have hS : (#(Fintype.piFinset N.S) : ℤ) ≤ (2 ^ n) ^ Fintype.card J := by
    rw [Fintype.card_piFinset]
    have : ∏ a, #(N.S a) ≤ ∏ _a : J, 2 ^ n := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun a _ => hn a
    rw [Finset.prod_const, card_univ] at this
    exact_mod_cast this
  calc _ ≤ ∑ z ∈ Fintype.piFinset N.S, |(∏ a, N.W a (z a)) * ∏ p ∈ pairs J, N.Ψ p.1 p.2 (z p.1) (z p.2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ Fintype.piFinset N.S, ((2 : ℤ) ^ B) ^ Fintype.card J * ((2 : ℤ) ^ B) ^ #(pairs J) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hW z) (hΨ z) (abs_nonneg _) (by positivity)
    _ = (#(Fintype.piFinset N.S) : ℤ) * (((2 : ℤ) ^ B) ^ Fintype.card J * ((2 : ℤ) ^ B) ^ #(pairs J)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ n) ^ Fintype.card J * (((2 : ℤ) ^ B) ^ Fintype.card J * ((2 : ℤ) ^ B) ^ #(pairs J)) :=
        mul_le_mul_of_nonneg_right hS (by positivity)
    _ = 2 ^ (Fintype.card J * n + (Fintype.card J + #(pairs J)) * B) := by
        rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_add_card_pairs_le J)) _)
end ClauseBound.Alg.Level
