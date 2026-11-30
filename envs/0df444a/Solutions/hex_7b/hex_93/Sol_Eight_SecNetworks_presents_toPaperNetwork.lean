-- Prove2me | solution 1 for Eight.SecNetworks.presents_toPaperNetwork
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T21:34:23.272197+00:00
-- url     : https://prove2.me/submissions/f70907a4-ca0f-410e-9053-5836ca35bcd5

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c9.hex_6b.Def_Eight_SecNetworks_Defs
import Definitions.hex_92.hex_bc.Def_SingleBitPieces_SecNetworks_LemGrouping
import Definitions.hex_44.hex_21.Def_ToTuring_Poly_Comb
import Mathlib.Tactic
import Definitions.hex_d7.hex_11.Def_Eight_SecNetworks_LemGrouping
import Theorems.hex_79.hex_0e.Thm_Eight_SecNetworks_gated_runs
import Theorems.hex_64.hex_60.Thm_Eight_SecNetworks_size_bits
import Theorems.hex_ce.hex_58.Thm_Eight_SecNetworks_Net_lab_toPaperNetwork
import Theorems.hex_8f.hex_b1.Thm_Eight_SecNetworks_Net_c_le
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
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
open Eight Eight.SecNetworks
open Groundwork Groundwork.Prog Finset Stepped
namespace Eight.SecNetworks
theorem _root_.solution {C : Type} [HasSize C] {Np : Procs C} {c : C} {g : ℕ} {N : Net g} {P B τ S : ℕ} (h : IsNetwork Np c N P B τ S) :
    Np.toPaperNetwork.Presents c N.toPaperNetwork (2 * τ + 1) (S + (size c + 2 * size g + 4 * P + 6)) where
  S_eq a := by
    change words (N.len a) = words (Np.len c a)
    rw [h.given.len_eq]
  c_eq a b hab := (h.given.cap_eq a b hab).symm
  lab_eq a b hab := by
    rw [Net.lab_toPaperNetwork h.is]
    change _ = words (Np.cap c a b)
    rw [h.given.cap_eq a b hab]
  W_runs a z hz := by
    have hz' : z.length = N.len a := hz.trans (h.given.len_eq a)
    have hrun := gated_runs h.τ_pos (h.given.mem_runs a z hz') (v := N.W a z) fun hb => h.given.W_runs a z (of_decide_eq_true hb)
    have hv : (if decide (z ∈ N.S a) = true then N.W a z else 0) = N.toPaperNetwork.W a z := by
      simp only [Net.toPaperNetwork, decide_eq_true_eq]
    rw [hv] at hrun
    refine hrun.mono le_rfl ?_
    have h1 : size a.val ≤ size g := by
      simp only [size_nat]
      exact Nat.succ_le_succ (Nat.size_le_size a.2.le)
    have h2 := h.is.len_le a
    simp only [size_prod, size_bits, hz']
    omega
  f_runs a b z θ hab hz hθ := by
    have hz' : z.length = N.len a := hz.trans (h.given.len_eq a)
    have hθ' : θ.length = N.c a b := hθ.trans (h.given.cap_eq a b hab)
    have hrun := gated_runs (M := mapIn memOfF Np.mem) (a := (c, ((a.val, b.val), (z, θ)))) h.τ_pos (mapIn_runs (h.given.mem_runs a z hz'))
      (v := N.f a b z θ) fun hb => h.given.f_runs a b hab z (of_decide_eq_true hb) θ (mem_words.2 hθ')
    have hv : (if decide (z ∈ N.S a) = true then N.f a b z θ else 0) = N.toPaperNetwork.f a b z θ := by
      simp only [Net.toPaperNetwork, decide_eq_true_eq, mem_words, hθ', hab, ne_eq, not_false_eq_true, true_and, and_true]
    rw [hv] at hrun
    refine hrun.mono le_rfl ?_
    have h1 : size a.val ≤ size g := by
      simp only [size_nat]
      exact Nat.succ_le_succ (Nat.size_le_size a.2.le)
    have h1' : size b.val ≤ size g := by
      simp only [size_nat]
      exact Nat.succ_le_succ (Nat.size_le_size b.2.le)
    have h2 := h.is.len_le a
    have h3 := Net.c_le h.is hab
    simp only [size_prod, size_bits, hz', hθ']
    omega
end Eight.SecNetworks
