-- Prove2me | solution 1 for SparsificationLemma.Mach.BL_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:08:23.194011+00:00
-- url     : https://prove2.me/submissions/17cdc2d9-98b9-432e-b5b5-4d9244de1f5f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_79.hex_93.Def_SparsificationLemma_Mach_Walk
import Definitions.hex_54.hex_69.Def_SparsificationLemma_Side
import Definitions.hex_50.hex_3e.Def_UniformInK_Tree_Tree
import Definitions.hex_10.hex_b5.Def_UniformInK_Spars_Main
import Definitions.hex_c1.hex_0f.Def_UniformInK_Top_Leaves
import Definitions.hex_3f.hex_52.Def_UniformInK_Top_Budget
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_4c.hex_23.Def_ClauseBound_Alg_End
import Definitions.hex_4f.hex_f8.Def_PaddedDescent_F_Top
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Definitions.hex_e1.hex_dc.Def_SparsificationLemma_Mach_Len
import Theorems.hex_2e.hex_3a.Thm_SparsificationLemma_Mach_map_walkL
import Theorems.hex_24.hex_c3.Thm_SparsificationLemma_Mach_codeP_eq
import Theorems.hex_d7.hex_32.Thm_SparsificationLemma_Mach_dec_encIn
import Theorems.hex_d5.hex_7d.Thm_SparsificationLemma_Mach_length_encIn
import Theorems.hex_48.hex_9e.Thm_SparsificationLemma_Mach_eL_encIn
import Theorems.hex_8c.hex_2a.Thm_SparsificationLemma_Mach_isKCNF_toN
import Theorems.hex_e9.hex_53.Thm_SparsificationLemma_Mach_pad_enough
import Theorems.hex_88.hex_5b.Thm_Groundwork_Decode_length_toN
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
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
import Theorems.hex_a2.hex_9d.Thm_UniformInK_stLeavesU
import Theorems.hex_8c.hex_5d.Thm_UniformInK_stParU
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
open SparsificationLemma SparsificationLemma.Mach
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSatRate UniformInK PaddedDescent PaddedDescent.F ClauseBound.Alg SparsificationLemma.Geo
namespace SparsificationLemma.Mach
theorem _root_.solution (k n s : ℕ) (φ : Sat3.CNF n) (hk : 1 ≤ k) (hs : s0U k ≤ s) (hφ : SatK.IsKCNF k φ) (hnil : [] ∉ φ) :
    BL (encIn s k φ, PaddedDescent.pad (eL (encIn s k φ))) = code (outTau k n (tauOf s) (Decode.toN φ)) := by
  obtain ⟨d1, d2, d3⟩ := dec_encIn s k n φ hk hφ.1
  have he := eL_encIn s k n φ hk hφ.1
  have hN := length_encIn s k φ
  obtain ⟨N, hNdef⟩ : ∃ N, N = (encIn s k φ).length := ⟨_, rfl⟩
  rw [← hNdef] at he hN
  have hm : φ.length ≤ φ.length * (k * (Nat.log2 (2 * n) + 1)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hk (Nat.succ_pos _))
  obtain ⟨hτ1, hτ2⟩ := (stParU k s hk).2 hs
  obtain ⟨e, hedef⟩ : ∃ e, e = eL (encIn s k φ) := ⟨_, rfl⟩
  rw [← hedef] at he ⊢
  have hlen : (PaddedDescent.pad e).length = 2 ^ e := List.length_replicate
  have hp2 := pad_enough (n / 2 ^ s) (k := k) (n := n) (m := (Decode.toN φ).length) (N := N) (by omega) (by omega) (by rw [Decode.length_toN]; omega)
  rw [← he, ← hlen] at hp2
  have hp1 : 2 * 2 ^ (n / 2 ^ s + 1) ≤ (PaddedDescent.pad e).length + 1 := by
    have : 2 ^ (n / 2 ^ s + 1) * 2 ≤ 2 ^ (n / 2 ^ s + 1) * (nodeLen k n (Decode.toN φ).length + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨w1, w2⟩ := map_walkL hk hτ1 hτ2 (isKCNF_toN hφ.1 hnil) (stLeavesU k n s hk hs) hp1 hp2
  have hke : k ≤ e ∧ Nat.size N ≤ e := by
    generalize n / 2 ^ s = a at he
    omega
  have hmin : min k (Nat.log 2 (PaddedDescent.pad e).length) = k := by
    rw [hlen, Nat.log_pow (by norm_num)]
    exact min_eq_left hke.1
  have hn : n ≤ (PaddedDescent.pad e).length := by
    have h1 : N < 2 ^ Nat.size N := Nat.lt_size_self N
    have h2 : 2 ^ Nat.size N ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hke.2
    omega
  simp only [BL, d1, d2, d3, hmin]
  rw [w1, codeP_eq fun Φ hΦ C hC l hl => ((w2 Φ hΦ C hC l hl).le).trans hn]
end SparsificationLemma.Mach
