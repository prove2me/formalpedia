-- Prove2me | solution 1 for SplitCount.leaf_runs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:50:35.939395+00:00
-- url     : https://prove2.me/submissions/ea24abe0-27d9-45e6-b050-26b8a316ca03

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_02.hex_80.Def_SplitCount_Defs
import Definitions.hex_f8.hex_c5.Def_SplitCount_Sizes
import Definitions.hex_58.hex_a8.Def_SplitCount_Width
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_31.hex_28.Def_SplitCount_Leaf
import Theorems.hex_98.hex_e7.Thm_SplitCount_leaf_size
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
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
import Theorems.hex_fd.hex_05.Thm_Sat3_DecidesTM_mono
import Theorems.hex_ec.hex_f1.Thm_Sat3_InRateTM_mono
import Theorems.hex_0f.hex_20.Thm_Sat3_InTimeTM_mono
import Theorems.hex_55.hex_25.Thm_SplitCount_stStepThree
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
open SplitCount
open Groundwork Groundwork.Prog Paper CountKSat Eight.Width Occ
namespace SplitCount
theorem _root_.solution {k Bl A : ℕ} {D : StepMachine (List Unit × Fml) ℕ} {δ δ' : ℝ} (hδ' : 0 ≤ δ')
    (hδB : δ' * ((1 + 3 * (((max k 3 : ℕ) : ℝ) - 3)) * ((Bl : ℝ) + 1)) ≤ δ / 3) (hD : CountsThree D δ' A) {n M : ℕ} (hn : n ≤ M) (h1 : 1 ≤ M) {x : NNode}
    (hx1 : x.1 = List.replicate n ()) (hxl : (leafF x.2).length ≤ Bl * n) (hxc : ∀ C ∈ leafF x.2, C.length ≤ max k 2 ∧ ∀ l ∈ C, l.1 < n) :
    (Stepped.mapIn leafPlain (Stepped.mapIn widthP D)).Runs x ⌊(A : ℝ) * (2 : ℝ) ^ (δ / 3 * n)⌋₊ (A * (leafConst k Bl * M ^ 2) ^ A) (cntN n (leafF x.2)) := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = leafF x.2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = max k 3 := ⟨_, rfl⟩
  rw [← hΨ] at hxl hxc ⊢
  have hw3 : 3 ≤ w := hw ▸ le_max_right _ _
  have hkw : max k 2 ≤ w := by rw [hw]; omega
  -- the width reduction («Second, …» in the proof of Corollary 6)
  obtain ⟨g1, g2, -, g4, g5, g6⟩ := stStepThree w n Ψ (fun C hC => (hxc C hC).1.trans hkw) fun C hC => (hxc C hC).2
  obtain ⟨p, hp⟩ : ∃ p, p = widthP (List.replicate n (), Ψ) := ⟨_, rfl⟩
  rw [← hp] at g1 g2 g4 g5 g6
  have hp2 : (List.replicate p.1.length (), p.2) = p := by rw [hp]; simp [widthP]
  -- counting for the 3-CNF (the first sentence of the proof of Corollary 6)
  obtain ⟨T, r, hT⟩ := hD p.1.length p.2 g1 g2
  rw [hp2, g6] at r
  have hx : widthP (leafPlain x) = p := by rw [hp, leafPlain, hx1, hΨ]
  refine (Stepped.mapIn_runs (Stepped.mapIn_runs (by rw [hx]; exact r))).mono (Nat.le_floor (hT.trans ?_)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ A))
  · -- «with a small enough value in place of δ»
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (Nat.cast_nonneg A)
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((w - 3 : ℕ) : ℝ) := ⟨_, rfl⟩
    have hq0 : 0 ≤ q := hq ▸ Nat.cast_nonneg _
    have c1 : ((max k 3 : ℕ) : ℝ) - 3 = q := by rw [hq, ← hw, Nat.cast_sub hw3]; norm_num
    rw [c1] at hδB
    have c2 : (p.2.length : ℝ) ≤ (Ψ.length : ℝ) + 3 * (q * (Ψ.length : ℝ)) := by rw [hq]; exact_mod_cast g5
    have c3 : (Ψ.length : ℝ) ≤ (Bl : ℝ) * n := by exact_mod_cast hxl
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have c4 : (Ψ.length : ℝ) ≤ ((Bl : ℝ) + 1) * n := by linarith
    have c5 : (1 + 3 * q) * (Ψ.length : ℝ) ≤ (1 + 3 * q) * (((Bl : ℝ) + 1) * n) := mul_le_mul_of_nonneg_left c4 (by positivity)
    calc δ' * (p.2.length : ℝ) ≤ δ' * ((1 + 3 * q) * (((Bl : ℝ) + 1) * n)) := mul_le_mul_of_nonneg_left (by linarith) hδ'
      _ = δ' * ((1 + 3 * q) * ((Bl : ℝ) + 1)) * n := by ring
      _ ≤ δ / 3 * n := mul_le_mul_of_nonneg_right hδB hn0
  · rw [leafConst, ← hw]
    exact leaf_size hn h1 hxl g1 g2 g4 g5
end SplitCount
