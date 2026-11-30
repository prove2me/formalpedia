-- Prove2me | solution 1 for ClauseBound.ParityChecks.ArithOL.argO_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:59:44.405284+00:00
-- url     : https://prove2.me/submissions/02d8e79a-a81c-4cde-82bc-266b32dc9673

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9b.hex_0a.Def_ClauseBound_ParityChecks_TopDefs
import Definitions.hex_b2.hex_a8.Def_ClauseBound_ParityChecks_Sizes
import Definitions.hex_30.hex_3b.Def_ClauseBound_ParityChecks_ArithAux
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_f1.hex_3a.Def_ClauseBound_TopN_ArithR
import Definitions.hex_f1.hex_3a.Def_ClauseBound_TopN_ArithR
import Definitions.hex_de.hex_74.Def_ClauseBound_TopN_Budget
import Definitions.hex_85.hex_b4.Def_ClauseBound_Alg_TopArith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_f3.hex_4c.Def_ClauseBound_ParityChecks_ArithOL
import Theorems.hex_36.hex_e6.Thm_ClauseBound_ParityChecks_ArithOL_UbO_le
import Theorems.hex_16.hex_77.Thm_ClauseBound_ParityChecks_ArithOL_gPO_le
import Theorems.hex_c9.hex_f9.Thm_ClauseBound_Alg_TopArith_two_g_div
import Theorems.hex_13.hex_01.Thm_ClauseBound_ParityChecks_Params_Big_pow_le_n
import Theorems.hex_d2.hex_7b.Thm_ClauseBound_TopN_Arith_b_le_D
import Theorems.hex_9a.hex_0d.Thm_ClauseBound_TopN_Arith_k_le_beta
import Theorems.hex_5c.hex_83.Thm_ClauseBound_TopN_Arith_lamS_mul_le
import Theorems.hex_ed.hex_8d.Thm_ClauseBound_TopN_Arith_pow_le_n
import Theorems.hex_f8.hex_00.Thm_ClauseBound_TopN_Arith_size_n_le
import Theorems.hex_4d.hex_ef.Thm_ClauseBound_TopN_Arith_succ_le_two_pow
import Theorems.hex_fe.hex_4d.Thm_ClauseBound_TopN_Arith_two_g_div
import Theorems.hex_4f.hex_18.Thm_ClauseBound_TopN_add_le_pow
import Theorems.hex_fe.hex_57.Thm_ClauseBound_TopN_mul_le_pow
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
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
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.ArithOL
open Groundwork PaddedDescent PaddedDescent.F CountKSatRate ClauseBound.Alg ClauseBound.Alg.TopArith ClauseBound.TopN ClauseBound.TopN.Arith
variable {k K n s C₀ : ℕ}
namespace ClauseBound.ParityChecks.ArithOL
theorem _root_.solution (hK : 2 ≤ K) (hn17 : K ^ 17 ≤ n) (hlt : n < K ^ (17 * C₀)) (hD : 2 ^ betaN k s ≤ n + 1) :
    K * (lamS K (3 * K ^ 8) (UbOL k K n (2 ^ betaN k s)) (PbOL K n (2 ^ betaN k s)) + bitsS K (3 * K ^ 8) (PbOL K n (2 ^ betaN k s)) 0)
      ≤ 2 ^ (5 * (17 * C₀ * K.size) + 16) := by
  have hK1 : 1 ≤ K := by omega
  have hn1 := succ_le_two_pow hlt
  have hz := size_n_le hlt
  obtain ⟨t, ht⟩ : ∃ t, t = 17 * C₀ * K.size := ⟨_, rfl⟩
  rw [← ht] at hn1 hz ⊢
  have hnt : n ≤ 2 ^ t := by omega
  have hKn : K ≤ n := by simpa using pow_le_n hK1 hn17 (j := 1) (by norm_num)
  have hn0 : 1 ≤ n := hK1.trans hKn
  have hKt : K ≤ 2 ^ t := hKn.trans hnt
  have hDt : 2 ^ betaN k s ≤ 2 ^ t := hD.trans hn1
  have hbt : betaN k s + 3 ≤ 2 ^ t := (b_le_D k s).trans hDt
  have hb1t : betaN k s + 1 ≤ 2 ^ t := by omega
  have hkt : k ≤ 2 ^ t := ((k_le_beta k s).trans (Nat.le_add_right _ 3)).trans hbt
  have hK16 : K ^ 16 ≤ 2 ^ t := (pow_le_n hK1 hn17 (by norm_num)).trans hnt
  have hK3 : K ^ 3 ≤ 2 ^ t := (pow_le_n hK1 hn17 (by norm_num)).trans hnt
  have hzt : n.size ≤ 2 ^ t := hz.trans Nat.lt_two_pow_self.le
  have u1 : 354 * k * n * (betaN k s + 1) ≤ 2 ^ (9 + t + t + t) := mul_le_pow (mul_le_pow (mul_le_pow (by norm_num) hkt) hnt) hb1t
  have u2 : 54 * K ^ 16 ≤ 2 ^ (6 + t) := mul_le_pow (by norm_num) hK16
  have hUb : UbOL k K n (2 ^ betaN k s) ≤ 2 ^ (3 * t + 10) := (UbO_le hn0).trans (add_le_pow u1 u2 (by omega) (by omega))
  have u3 : betaN k s + 2 + n.size ≤ 2 ^ (t + 1) := by rw [pow_succ]; omega
  have u4 : 2 * n ≤ 2 ^ (1 + t) := mul_le_pow (by norm_num) hnt
  have hgP : 3 * K ^ 8 * PbOL K n (2 ^ betaN k s) ≤ 2 ^ (11 + (1 + t) + t + t + (t + 1)) :=
    (gPO_le hn0 (pow_le_n hK1 hn17 (by norm_num))).trans (mul_le_pow (mul_le_pow (mul_le_pow (mul_le_pow (by norm_num) u4) hDt) hb1t) u3)
  have hlam : lamS K (3 * K ^ 8) (UbOL k K n (2 ^ betaN k s)) (PbOL K n (2 ^ betaN k s)) ≤ 2 ^ (4 * t + 14) := by
    have h1 := lamS_mul_le K (3 * K ^ 8) (UbOL k K n (2 ^ betaN k s)) (PbOL K n (2 ^ betaN k s))
    have h2 : lamS K (3 * K ^ 8) (UbOL k K n (2 ^ betaN k s)) (PbOL K n (2 ^ betaN k s)) ≤
        lamS K (3 * K ^ 8) (UbOL k K n (2 ^ betaN k s)) (PbOL K n (2 ^ betaN k s)) * K ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
    have h3 : K ^ 3 + K * UbOL k K n (2 ^ betaN k s) ≤ 2 ^ (4 * t + 11) := add_le_pow hK3 (mul_le_pow hKt hUb) (by omega) (by omega)
    exact (h2.trans h1).trans (add_le_pow h3 hgP (by omega) (by omega))
  have hB : bitsS K (3 * K ^ 8) (PbOL K n (2 ^ betaN k s)) 0 ≤ 2 ^ (11 + (1 + t) + t + t + (t + 1) + 1) := by
    have e : bitsS K (3 * K ^ 8) (PbOL K n (2 ^ betaN k s)) 0 = PbOL K n (2 ^ betaN k s) * (6 * K ^ 7) := by simp [bitsS, Arith.two_g_div hK1]
    have h7 : K ^ 7 ≤ K ^ 8 := Nat.pow_le_pow_right hK1 (by norm_num)
    rw [e, pow_succ]
    calc PbOL K n (2 ^ betaN k s) * (6 * K ^ 7) ≤ PbOL K n (2 ^ betaN k s) * (6 * K ^ 8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h7)
      _ = 3 * K ^ 8 * PbOL K n (2 ^ betaN k s) * 2 := by ring
      _ ≤ 2 ^ (11 + (1 + t) + t + t + (t + 1)) * 2 := Nat.mul_le_mul_right _ hgP
  have hsum := add_le_pow (r := 4 * t + 15) hlam hB (by omega) (by omega)
  exact (mul_le_pow hKt hsum).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
end ClauseBound.ParityChecks.ArithOL
