-- Prove2me | solution 1 for SparsificationLemma.stGen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:24:22.724541+00:00
-- url     : https://prove2.me/submissions/ceb3d5b6-47a3-42c8-b9d1-9b319da52a9e

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_bd.Def_SparsificationLemma_Defs
import Definitions.hex_a3.hex_72.Def_CountKSatRate_Tree
import Definitions.hex_8f.hex_91.Def_SparsificationLemma_Iface
import Definitions.hex_9c.hex_7f.Def_SparsificationLemma_Shrink
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Mathlib.Tactic.Ring
import Definitions.hex_90.hex_12.Def_SparsificationLemma_Gen
import Theorems.hex_ba.hex_0d.Thm_SparsificationLemma_Gen_withSideClauses
import Theorems.hex_f8.hex_bb.Thm_SparsificationLemma_Gen_occN_out_le
import Theorems.hex_cd.hex_dd.Thm_CountKSatRate_Leaf_length_occ_sideU_le
import Theorems.hex_f1.hex_58.Thm_CountKSatRate_Leaf_mem_sideU
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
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
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map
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
open SparsificationLemma
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate UniformInK
open PaddedDescent.F.Mark (occ)
namespace SparsificationLemma
theorem _root_.solution (hSide : StSide) : StGen := by
  intro k τ n D θ β hk hτ hT hD ψ hψ
  have hB : n * τ + k * ((k - 1) * n) ≤ (n + k * ((k - 1) * n)) * τ := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hτ) _
  obtain ⟨c1, c2, -⟩ := Gen.withSideClauses hτ hT hD hψ hB
  have e : leaves (stepC θ k) D (rootP ψ, taut n) = (tree θ k D ψ).map fun x => (x.1, x.2 ++ taut n) := hSide θ k D (rootP ψ) (taut n)
  rw [e] at c1 c2
  have c2' := fun x (hx : x ∈ tree θ k D ψ) => c2 _ (List.mem_map_of_mem hx)
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => (c2' x hx).2.2.2.2.2⟩
  · have := (c2' x hx).1
    simpa [stepC] using this
  · simpa [outputs] using c1
  · intro Φ hΦ
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hΦ
    obtain ⟨-, -, d3, d4, d5, -⟩ := c2' x hx
    refine ⟨fun C hC => ?_, fun v => ?_⟩
    · rcases List.mem_append.1 (List.mem_dedup.1 hC) with hC | hC
      · obtain ⟨h2, h3⟩ := CountKSatRate.Leaf.mem_sideU.1 hC
        exact ⟨fun h0 => by simp [h0] at h3, by omega, (d5 C (List.mem_append_left _ h2)).2⟩
      · exact d3 C hC
    · refine (Gen.occN_out_le x v).trans ?_
      rw [occN, leafM, occ, List.filter_append, List.length_append]
      have h1 := CountKSatRate.Leaf.length_occ_sideU_le x.2 v
      have h2 : (occ x.1 v).length ≤ 2 * ∑ j ∈ range k, θ j := d4 v
      rw [occ] at h1 h2
      omega
end SparsificationLemma
