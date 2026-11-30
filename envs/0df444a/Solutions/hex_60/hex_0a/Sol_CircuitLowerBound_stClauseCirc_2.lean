-- Prove2me | solution 2 for CircuitLowerBound.stClauseCirc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:24:54.652696+00:00
-- url     : https://prove2.me/submissions/e122b913-f770-4843-92e2-549eda6e4536

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_54.hex_f4.Def_CircuitLowerBound_Circ_Blocks
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_c2.hex_c4.Def_ToTuring_Poly_Words
import Mathlib.Tactic
import Definitions.hex_81.hex_5b.Def_CircuitLowerBound_Circ_Clause
import Theorems.hex_29.hex_46.Thm_CircuitLowerBound_Clause_length_gatesC
import Theorems.hex_2e.hex_0b.Thm_CircuitLowerBound_Clause_length_outsL
import Theorems.hex_29.hex_6f.Thm_CircuitLowerBound_Clause_wfa_gatesC
import Theorems.hex_e2.hex_04.Thm_CircuitLowerBound_Clause_outsL_lt
import Theorems.hex_fb.hex_62.Thm_CircuitLowerBound_Clause_core_val
import Theorems.hex_9f.hex_4a.Thm_CircuitLowerBound_Clause_prevW_polyT
import Theorems.hex_d2.hex_ec.Thm_CircuitLowerBound_Clause_litI_polyT
import Theorems.hex_8c.hex_f0.Thm_CircuitLowerBound_Clause_fbit_polyT
import Theorems.hex_6d.hex_57.Thm_CircuitLowerBound_Clause_Ew_polyT
import Theorems.hex_d7.hex_cd.Thm_CircuitLowerBound_Clause_selGate_polyT
import Theorems.hex_ef.hex_de.Thm_CircuitLowerBound_Clause_Fw_polyT
import Theorems.hex_47.hex_44.Thm_CircuitLowerBound_Clause_fldGate_polyT
import Theorems.hex_89.hex_f6.Thm_CircuitLowerBound_Clause_cinT_polyT
import Theorems.hex_92.hex_4d.Thm_CircuitLowerBound_Clause_cinQ_polyT
import Theorems.hex_8d.hex_b4.Thm_CircuitLowerBound_Clause_timeBit_polyT
import Theorems.hex_ec.hex_3d.Thm_CircuitLowerBound_Clause_dWire_polyT
import Theorems.hex_77.hex_91.Thm_CircuitLowerBound_Clause_szL_polyT
import Theorems.hex_ed.hex_19.Thm_CircuitLowerBound_Clause_offA_polyT
import Theorems.hex_f8.hex_62.Thm_CircuitLowerBound_Clause_kb_polyT
import Theorems.hex_74.hex_76.Thm_CircuitLowerBound_Clause_lam_polyT
import Theorems.hex_2d.hex_55.Thm_CircuitLowerBound_Clause_tab_polyT
import Theorems.hex_af.hex_1f.Thm_CircuitLowerBound_Clause_bt_polyT
import Theorems.hex_83.hex_af.Thm_CircuitLowerBound_Clause_bq_polyT
import Theorems.hex_15.hex_b1.Thm_CircuitLowerBound_Clause_rb_polyT
import Theorems.hex_9e.hex_3d.Thm_CircuitLowerBound_Clause_nb_polyT
import Theorems.hex_86.hex_59.Thm_CircuitLowerBound_Clause_dSum_polyT
import Theorems.hex_19.hex_65.Thm_CircuitLowerBound_Clause_B_polyT
import Theorems.hex_2c.hex_83.Thm_CircuitLowerBound_Clause_pick3
import Theorems.hex_2d.hex_61.Thm_CircuitLowerBound_Clause_dq_le_dSum
import Theorems.hex_05.hex_9f.Thm_CircuitLowerBound_Blocks_length_flatMap_const
import Theorems.hex_d5.hex_12.Thm_CircuitLowerBound_Blocks_wf_of_wfa
import Theorems.hex_23.hex_71.Thm_Groundwork_Decode_clauseDec_polyT
import Theorems.hex_47.hex_d6.Thm_Groundwork_Decode_slotDec_polyT
import Theorems.hex_41.hex_05.Thm_Groundwork_Decode_width_polyT
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_59.hex_74.Thm_Groundwork_PolyT_any
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_87.hex_51.Thm_Groundwork_PolyT_contains
import Theorems.hex_6c.hex_05.Thm_Groundwork_PolyT_count
import Theorems.hex_89.hex_c0.Thm_Groundwork_PolyT_countP
import Theorems.hex_b7.hex_1b.Thm_Groundwork_PolyT_decide_mem
import Theorems.hex_ea.hex_34.Thm_Groundwork_PolyT_dedup
import Theorems.hex_be.hex_1b.Thm_Groundwork_PolyT_div
import Theorems.hex_19.hex_d9.Thm_Groundwork_PolyT_div_pow
import Theorems.hex_fd.hex_6b.Thm_Groundwork_PolyT_dropWhile
import Theorems.hex_c6.hex_24.Thm_Groundwork_PolyT_elem
import Theorems.hex_f6.hex_ab.Thm_Groundwork_PolyT_filter
import Theorems.hex_c4.hex_a6.Thm_Groundwork_PolyT_filterMap
import Theorems.hex_62.hex_e5.Thm_Groundwork_PolyT_flatMap
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_df.hex_ff.Thm_Groundwork_PolyT_idxOf
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_36.hex_ba.Thm_Groundwork_PolyT_mod
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_81.hex_72.Thm_Groundwork_PolyT_optionElim
import Theorems.hex_4d.hex_f9.Thm_Groundwork_PolyT_pow_const
import Theorems.hex_85.hex_f5.Thm_Groundwork_PolyT_prodMk
import Theorems.hex_60.hex_b3.Thm_Groundwork_PolyT_product
import Theorems.hex_f6.hex_28.Thm_Groundwork_PolyT_snd
import Theorems.hex_0a.hex_8c.Thm_Groundwork_PolyT_sprod
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
import Theorems.hex_36.hex_72.Thm_Groundwork_PolyT_sumElim
import Theorems.hex_19.hex_1d.Thm_Groundwork_PolyT_takeWhile
import Theorems.hex_21.hex_44.Thm_Groundwork_PolyT_testBit
import Theorems.hex_b0.hex_2c.Thm_Groundwork_Sparsify_polyT_addP
import Theorems.hex_7b.hex_03.Thm_Groundwork_Sparsify_polyT_canonP
import Theorems.hex_a4.hex_b1.Thm_Groundwork_Sparsify_polyT_greedyP
import Theorems.hex_3e.hex_2d.Thm_Groundwork_Sparsify_polyT_litsOf
import Theorems.hex_58.hex_56.Thm_Groundwork_Sparsify_polyT_minusP
import Theorems.hex_05.hex_42.Thm_Groundwork_Sparsify_polyT_overP
import Theorems.hex_3c.hex_94.Thm_Groundwork_Sparsify_polyT_pickP
import Theorems.hex_96.hex_37.Thm_Groundwork_Sparsify_polyT_redP
import Theorems.hex_b7.hex_fd.Thm_Groundwork_Sparsify_polyT_rootP
import Theorems.hex_ab.hex_e9.Thm_Groundwork_Sparsify_polyT_stepP
import Theorems.hex_6d.hex_ae.Thm_Groundwork_Sparsify_polyT_subP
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
import Theorems.hex_aa.hex_0a.Thm_Groundwork_block_polyT
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
import Theorems.hex_6d.hex_3a.Thm_Groundwork_query0_polyT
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
import Theorems.hex_c7.hex_60.Thm_Groundwork_tri_polyT
import Theorems.hex_a4.hex_74.Thm_P2M_Groundwork_PolyT_chunks__bc5b8682856d
import Theorems.hex_c4.hex_6c.Thm_P2M_Groundwork_PolyT_cond__4c673073da15
import Theorems.hex_f7.hex_fc.Thm_P2M_Groundwork_PolyT_cons__3a60f43a3b86
import Theorems.hex_a0.hex_24.Thm_P2M_Groundwork_PolyT_find__e812ffd764ea
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
import Theorems.hex_88.hex_8b.Thm_P2M_Groundwork_PolyT_inl__78f4b62d65a1
import Theorems.hex_79.hex_df.Thm_P2M_Groundwork_PolyT_inr__53ca1f30b2d3
import Theorems.hex_d2.hex_e5.Thm_P2M_Groundwork_PolyT_ite__226169acf219
import Theorems.hex_3f.hex_d1.Thm_P2M_Groundwork_PolyT_log2__935ea318e2e8
import Theorems.hex_7a.hex_a9.Thm_P2M_Groundwork_PolyT_ofWord__0eb069943014
import Theorems.hex_6f.hex_03.Thm_P2M_Groundwork_PolyT_size__c8c8eb1b342f
import Theorems.hex_cc.hex_6e.Thm_P2M_Groundwork_PolyT_some__e6a32bd6af45
attribute [local fun_prop] Groundwork.Decode.clauseDec_polyT
attribute [local fun_prop] Groundwork.Decode.slotDec_polyT
attribute [local fun_prop] Groundwork.Decode.width_polyT
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.any
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.contains
attribute [local fun_prop] Groundwork.PolyT.count
attribute [local fun_prop] Groundwork.PolyT.countP
attribute [local fun_prop] Groundwork.PolyT.decide_mem
attribute [local fun_prop] Groundwork.PolyT.dedup
attribute [local fun_prop] Groundwork.PolyT.div
attribute [local fun_prop] Groundwork.PolyT.div_pow
attribute [local fun_prop] Groundwork.PolyT.dropWhile
attribute [local fun_prop] Groundwork.PolyT.elem
attribute [local fun_prop] Groundwork.PolyT.filter
attribute [local fun_prop] Groundwork.PolyT.filterMap
attribute [local fun_prop] Groundwork.PolyT.flatMap
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.idxOf
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.mod
attribute [local fun_prop] Groundwork.PolyT.mul
attribute [local fun_prop] Groundwork.PolyT.optionElim
attribute [local fun_prop] Groundwork.PolyT.pow_const
attribute [local fun_prop] Groundwork.PolyT.prodMk
attribute [local fun_prop] Groundwork.PolyT.product
attribute [local fun_prop] Groundwork.PolyT.snd
attribute [local fun_prop] Groundwork.PolyT.sprod
attribute [local fun_prop] Groundwork.PolyT.sum
attribute [local fun_prop] Groundwork.PolyT.sumElim
attribute [local fun_prop] Groundwork.PolyT.takeWhile
attribute [local fun_prop] Groundwork.PolyT.testBit
attribute [local fun_prop] Groundwork.Sparsify.polyT_addP
attribute [local fun_prop] Groundwork.Sparsify.polyT_canonP
attribute [local fun_prop] Groundwork.Sparsify.polyT_greedyP
attribute [local fun_prop] Groundwork.Sparsify.polyT_litsOf
attribute [local fun_prop] Groundwork.Sparsify.polyT_minusP
attribute [local fun_prop] Groundwork.Sparsify.polyT_overP
attribute [local fun_prop] Groundwork.Sparsify.polyT_pickP
attribute [local fun_prop] Groundwork.Sparsify.polyT_redP
attribute [local fun_prop] Groundwork.Sparsify.polyT_rootP
attribute [local fun_prop] Groundwork.Sparsify.polyT_stepP
attribute [local fun_prop] Groundwork.Sparsify.polyT_subP
attribute [local fun_prop] Groundwork.block_polyT
attribute [local fun_prop] Groundwork.query0_polyT
attribute [local fun_prop] Groundwork.tri_polyT
attribute [local fun_prop] P2M_Groundwork_PolyT_chunks__bc5b8682856d
attribute [local fun_prop] P2M_Groundwork_PolyT_cond__4c673073da15
attribute [local fun_prop] P2M_Groundwork_PolyT_cons__3a60f43a3b86
attribute [local fun_prop] P2M_Groundwork_PolyT_find__e812ffd764ea
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f
attribute [local fun_prop] P2M_Groundwork_PolyT_inl__78f4b62d65a1
attribute [local fun_prop] P2M_Groundwork_PolyT_inr__53ca1f30b2d3
attribute [local fun_prop] P2M_Groundwork_PolyT_ite__226169acf219
attribute [local fun_prop] P2M_Groundwork_PolyT_log2__935ea318e2e8
attribute [local fun_prop] P2M_Groundwork_PolyT_ofWord__0eb069943014
attribute [local fun_prop] P2M_Groundwork_PolyT_size__c8c8eb1b342f
attribute [local fun_prop] P2M_Groundwork_PolyT_some__e6a32bd6af45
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


attribute [local fun_prop] CircuitLowerBound.Clause.prevW_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.litI_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.fbit_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.Ew_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.selGate_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.Fw_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.fldGate_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.cinT_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.cinQ_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.timeBit_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.dWire_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.szL_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.offA_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.kb_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.lam_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.tab_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.bt_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.bq_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.rb_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.nb_polyT
attribute [local fun_prop] CircuitLowerBound.Clause.dSum_polyT

set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Groundwork CircuitLowerBound.Blocks CircuitLowerBound.Clause
namespace CircuitLowerBound
theorem _root_.solution : StClauseCirc := by
  refine ⟨36, fun e => 2 + rb e * (tab e).length + (tab e).length * (3 * (5 + kb e + Nat.size (dSum (tab e)))), B, B_polyT, fun e L P hF => ?_⟩
  obtain ⟨h1, h2⟩ := hF
  have hbt2 : 2 * bt e L ≤ L - kb e - lam e - 2 := by unfold bt; omega
  have hbt1 : 1 ≤ bt e L := by
    by_contra h
    have h0 : bt e L = 0 := by omega
    rw [h0] at h2
    simp at h2
  have hbq : bq e L = bt e L + lam e := rfl
  have hn : nb e L = rb e + bt e L + bq e L := rfl
  have hL' : bq e L + bt e L + 2 + kb e ≤ L := by omega
  have hR : (tab e).length < 2 ^ rb e := Nat.lt_size_self _
  have hB : B (e, List.replicate L (), P) =
      coreB (nb e L) (bq e L) (bt e L) (rb e) (kb e) (min (Nat.size (dSum (tab e))) (bq e L + 1)) L P (tab e) := by
    simp only [B, List.length_replicate]
    rw [min_eq_left (by omega : bq e L ≤ L), min_eq_left (by omega : kb e ≤ L)]
  rw [hB]
  simp only [coreB]
  obtain ⟨Dq, hDq⟩ : ∃ Dq, Dq = min (Nat.size (dSum (tab e))) (bq e L + 1) := ⟨_, rfl⟩
  rw [← hDq]
  have hD : ∀ k ι i, Dq ≤ i → i < bq e L + 1 → (litI ((tab e).getD k zeroCl) ι).2.2.2.1.testBit i = false := by
    intro k ι i hi1 hi2
    have hs : Nat.size (dSum (tab e)) ≤ i := by omega
    exact Nat.testBit_eq_false_of_lt (lt_of_le_of_lt (dq_le_dSum (tab e) k ι) ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) hs)))
  have hlen := length_gatesC (nb e L) (bq e L) (bt e L) (rb e) (kb e) Dq P (tab e)
  have hol := length_outsL hL' (nb e L) (rb e) (tab e).length Dq
  refine ⟨wf_of_wfa (wfa_gatesC (by omega) (by omega) _ _ _ _), ?_, ?_, ?_, ?_⟩
  · rw [hlen]
    have g1 : (tab e).length * (3 * (5 + kb e + Dq)) ≤ (tab e).length * (3 * (5 + kb e + Nat.size (dSum (tab e)))) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold szL
    omega
  · rw [length_flatMap_const _ hol 3]
    omega
  · intro w hw
    obtain ⟨ι, hι, hw⟩ := List.mem_flatMap.1 hw
    rw [hlen]
    exact outsL_lt _ _ _ _ _ _ _ _ (List.mem_range.1 hι) w hw
  · intro j hj i hi
    obtain ⟨rest, hr⟩ := pick3 (outsL (nb e L) (bq e L) (bt e L) (rb e) (tab e).length (kb e) Dq L) hol hi
    obtain ⟨c1, c2⟩ := core_val hn hbt1 hR hL' hD hj hi _ rfl _ rfl (P := P)
    have hg : ((List.range 3).flatMap (outsL (nb e L) (bq e L) (bt e L) (rb e) (tab e).length (kb e) Dq L)).getD (i * (L + 1) + L) 0 =
        (outsL (nb e L) (bq e L) (bt e L) (rb e) (tab e).length (kb e) Dq L i).getD L 0 := by
      have e1 : ((List.range 3).flatMap (outsL (nb e L) (bq e L) (bt e L) (rb e) (tab e).length (kb e) Dq L)).getD (i * (L + 1) + L) 0 =
          (((List.range 3).flatMap (outsL (nb e L) (bq e L) (bt e L) (rb e) (tab e).length (kb e) Dq L)).drop (i * (L + 1))).getD L 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [e1, hr, List.getD_append _ _ _ _ (by rw [hol]; omega)]
    rw [hr, List.take_append_of_le_length (by rw [hol]; omega), hg]
    have hcl : (clauseAt e L P j).getD i (0, false) =
        litAt e L P (j / 2 ^ bq e L % 2 ^ bt e L) (j % 2 ^ bq e L) (litI ((tab e).getD (j / 2 ^ (bt e L + bq e L)) zeroCl) i) := by
      interval_cases i <;> rfl
    rw [hcl, litAt, vidx]
    exact Prod.ext c1 c2
end CircuitLowerBound
