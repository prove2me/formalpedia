-- Prove2me | solution 1 for PaddedDescent.F.stA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:34:27.609261+00:00
-- url     : https://prove2.me/submissions/5bf6fcc0-61cc-4666-a6a0-3318865960c2

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_1c.hex_35.Def_PaddedDescent_F_ArithSched
import Definitions.hex_99.hex_0c.Def_PaddedDescent_F_ArithFits
import Definitions.hex_55.hex_fd.Def_PaddedDescent_F_ArithTopInv
import Definitions.hex_e0.hex_a9.Def_PaddedDescent_F_ArithMark
import Definitions.hex_b2.hex_24.Def_PaddedDescent_F_ArithA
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
import Theorems.hex_33.hex_e7.Thm_PaddedDescent_F_Arith_Qmof_lt
import Theorems.hex_38.hex_d8.Thm_PaddedDescent_F_Arith_Ytop_ge
import Theorems.hex_39.hex_30.Thm_PaddedDescent_F_Arith_Zof_ge
import Theorems.hex_da.hex_1a.Thm_PaddedDescent_F_Arith_Zof_le_Qmof
import Theorems.hex_85.hex_4c.Thm_PaddedDescent_F_Arith_chain_schedL
import Theorems.hex_da.hex_5a.Thm_PaddedDescent_F_Arith_clauses_le
import Theorems.hex_d1.hex_ec.Thm_PaddedDescent_F_Arith_exponents_le
import Theorems.hex_9c.hex_d5.Thm_PaddedDescent_F_Arith_fits_of_inv
import Theorems.hex_75.hex_e0.Thm_PaddedDescent_F_Arith_hundred_Ytop_le
import Theorems.hex_12.hex_af.Thm_PaddedDescent_F_Arith_inv_at_top
import Theorems.hex_79.hex_be.Thm_PaddedDescent_F_Arith_layLen_le
import Theorems.hex_2e.hex_16.Thm_PaddedDescent_F_Arith_layers_last
import Theorems.hex_0f.hex_82.Thm_PaddedDescent_F_Arith_nProf_le
import Theorems.hex_cb.hex_b2.Thm_PaddedDescent_F_Arith_poly_le
import Theorems.hex_14.hex_ab.Thm_PaddedDescent_F_Arith_schedLen_le
import Theorems.hex_15.hex_c9.Thm_PaddedDescent_F_Arith_top_col
import Theorems.hex_12.hex_c9.Thm_PaddedDescent_F_Arith_top_lab
import Theorems.hex_b1.hex_96.Thm_PaddedDescent_F_Arith_top_st
import Theorems.hex_5b.hex_48.Thm_PaddedDescent_F_Arith_top_tab
import Theorems.hex_e5.hex_e0.Thm_PaddedDescent_Kseq_ge
import Theorems.hex_e3.hex_fb.Thm_PaddedDescent_Ytop_sOf_pow_le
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
open PaddedDescent PaddedDescent.F
open Arith
namespace PaddedDescent.F
theorem _root_.solution : StA := by
  intro k n F Δ hs hF hk hΔ
  have hY : Ytop (sOf n) ^ 6 ≤ n := Ytop_sOf_pow_le (by norm_num) hs
  have hF' : 2 ^ (8 * Xof (sOf n) n) ≤ F := hF
  have hE := exponents_le hY
  have hn : 6 ≤ n := by
    have h1 := hundred_Ytop_le hY
    have h2 := Ytop_ge (sOf n)
    omega
  have hfits := fits_of_inv (F := F) (e := 8 * Xof (sOf n) n) (Lw := 2 * Lof (sOf n) n) (Zof_ge (sOf n))
    (Zof_le_Qmof k (sOf n) n) (Qmof_lt hk hY) (poly_le hk hY) (by omega)
    (by
      have e : Lof (sOf n) n * (2 * Kseq (depthOf (sOf n)) ^ 2) = 2 * (Lof (sOf n) n * Kseq (depthOf (sOf n)) ^ 2) := by ring
      omega)
    (by omega) (by omega) hF' (depthOf (sOf n)) le_rfl _ _ _ (inv_at_top hk hΔ hY)
  refine ⟨?_, schedLen_le hs (by norm_num) hF⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, layLen_le hs (by norm_num) hF hk hΔ, layers_last hΔ hn, by positivity, le_rfl, clauses_le hΔ _⟩ <;> simp only [List.length_replicate]
  · exact chain_schedL _
  · exact le_trans (by norm_num) (Kseq_ge _)
  · exact top_col hY hF'
  · exact top_st hΔ hY hF'
  · exact top_lab hΔ hY hF'
  · exact top_tab hk hΔ hY hF'
  · exact hfits
  · exact nProf_le hs (by norm_num) hF hΔ
end PaddedDescent.F
