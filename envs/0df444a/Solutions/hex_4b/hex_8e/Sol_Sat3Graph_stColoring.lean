-- Prove2me | solution 1 for Sat3Graph.stColoring
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:13:46.374919+00:00
-- url     : https://prove2.me/submissions/9a32bc4d-b54a-46d8-b62a-c86ac7cdd8b0

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_be.hex_0c.Def_Sat3Graph_Defs
import Definitions.hex_45.hex_17.Def_Sat3Graph_Split
import Definitions.hex_0d.hex_c8.Def_SplitSat_Leaf
import Definitions.hex_25.hex_f8.Def_GraphProblems_Color
import Definitions.hex_f4.hex_16.Def_GraphProblems_Read
import Mathlib.Tactic
import Definitions.hex_8a.hex_58.Def_Sat3Graph_Coloring
import Theorems.hex_af.hex_24.Thm_Sat3Graph_numFresh_colorF
import Theorems.hex_1c.hex_16.Thm_GraphProblems_stAdj
import Theorems.hex_10.hex_d1.Thm_GraphProblems_stColor
import Theorems.hex_00.hex_f1.Thm_GraphProblems_stDecideColor
import Theorems.hex_8e.hex_00.Thm_GraphProblems_stRead1
import Theorems.hex_6e.hex_de.Thm_GraphProblems_stShapeColor
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_ea.hex_34.Thm_Groundwork_PolyT_dedup
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_f6.hex_58.Thm_Groundwork_Stepped_mapIn_runs
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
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
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono
import Theorems.hex_b3.hex_9e.Thm_Sat3Graph_cntN_of_dedup
import Theorems.hex_e4.hex_43.Thm_Sat3Graph_exists_bounds
import Theorems.hex_d7.hex_ba.Thm_Sat3Graph_numFresh_dedup_le
import Theorems.hex_0f.hex_0a.Thm_Sat3Graph_sat_iff_cntN
import Theorems.hex_2c.hex_26.Thm_Sat3Graph_splitN_spec
import Theorems.hex_72.hex_7a.Thm_SplitSat_widthP_replicate
attribute [local fun_prop] Groundwork.PolyT.dedup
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
open Sat3Graph
open Groundwork Groundwork.Prog CountKSat GraphProblems Paper Eight.Width SplitSat
namespace Sat3Graph
theorem _root_.solution : StColoring := by
  intro k hk δ δ₃ _ h0 hle D c hD
  obtain ⟨c', hc'⟩ := exists_bounds (δ := δ) (2 * k - 3) c h0 (by rw [Nat.cast_sub (by omega)]; push_cast; exact hle)
  refine ⟨c', fun n G => ?_⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = (colorF k n (matrix G)).dedup := ⟨_, rfl⟩
  have hvars : ∀ C ∈ φ, ∀ l ∈ C, l.1 < n * k := by
    intro C hC
    rw [hφ] at hC
    exact (stShapeColor k n _ C (List.mem_dedup.1 hC)).2
  have hfresh : numFresh φ ≤ (k - 3) * n := by
    rw [hφ]
    exact (numFresh_dedup_le _).trans (numFresh_colorF k n _)
  have hN : n * k + numFresh φ ≤ (2 * k - 3) * (n + 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have e1 : 2 * (j + 3) - 3 = 2 * j + 3 := by omega
    have e2 : j + 3 - 3 = j := by omega
    rw [e2] at hfresh
    rw [e1]
    have e3 : (2 * j + 3) * (n + 1) = n * (j + 3) + j * n + (2 * j + 3) := by ring
    omega
  obtain ⟨h3, hnd, hsat⟩ := splitN_spec hvars
  obtain ⟨T, b, hr, hb, hTle⟩ := hD (n * k + numFresh φ) (splitN (n * k) φ) h3 hnd
  have hin : widthP (readC k (code G)) = (List.replicate (n * k + numFresh φ) (), splitN (n * k) φ) := by
    have e : readC k (code G) = (List.replicate (n * k) (), φ) := by
      rw [hφ]
      simp [readC, stRead1 n G]
    rw [e, widthP_replicate]
  obtain ⟨k1, k2⟩ := hc' n _ T hN hTle
  rw [← hin] at hr
  refine ⟨T, b, (Stepped.mapIn_runs (f := fun x => widthP (readC k x)) (a := code G) hr).mono le_rfl k1, ?_, k2⟩
  rw [hb, hsat, sat_iff_cntN hvars, hφ, cntN_of_dedup, stColor stAdj k n G]
  exact (stDecideColor k n G).symm
end Sat3Graph
