-- Prove2me | solution 1 for ClauseBound.Alg.GridPresents.gridN_f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:26:01.979207+00:00
-- url     : https://prove2.me/submissions/bbf0523c-ecf4-48ea-94d5-c5b133466683

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8e.hex_69.Def_ClauseBound_Alg_GridNet
import Definitions.hex_61.hex_b9.Def_PaddedDescent_F_RebalF
import Definitions.hex_86.hex_dc.Def_StepMachines_Prog_SidePresents
import Definitions.hex_a9.hex_eb.Def_ClauseBound_Alg_GridPresents
import Theorems.hex_23.hex_87.Thm_ClauseBound_Alg_GridPresents_grid_core
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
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
attribute [local fun_prop] Groundwork.PolyT.length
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
open ClauseBound ClauseBound.Alg ClauseBound.Alg.GridPresents
open Finset Groundwork Groundwork.Prog Groundwork.Grid PaddedDescent.F ClauseBound.Alg.GridNet
variable (P : PiecesF) (pad : U) (p d : ℕ) (tr : Bool) (h ℓ y : ℕ)
variable {P pad p d tr h ℓ y}
variable (P pad p d tr h ℓ y)
namespace ClauseBound.Alg.GridPresents
theorem _root_.solution (Rm : Inst (Fin (p * d)) (List Bool)) {a b : Fin (nParts p d tr)} (hab : a ≠ b) {z θ : List Bool}
    (hz : z.length = nMemb p d tr * (p * d) * ℓ) (hθ : θ.length = capG P p d tr h ℓ y a b) :
    (gridN P pad p d tr h ℓ y Rm).f a b z θ =
      (∏ i : Fin (nMemb p d tr), if heG p d ℓ z i (nodeG d tr b i) = block ℓ i θ then 1 else 0) *
      ∏ k : Fin (nMemb p d tr) × Fin (nMemb p d tr) with k.1 < k.2, item P pad p d tr h ℓ y a b z θ k.1 k.2 := by
  have e : (gridN P pad p d tr h ℓ y Rm).f a b z θ =
      if θ ∈ (gridCl P pad p d tr h ℓ y (gridR p d tr ℓ Rm) (min a b) (max a b)).D then
        (gridNet P pad p d tr h ℓ y (gridR p d tr ℓ Rm)).f a b ((stC p d tr ℓ).dec z)
          ((gridCl P pad p d tr h ℓ y (gridR p d tr ℓ Rm) (min a b) (max a b)).dec θ) else 0 := rfl
  unfold capG at hθ
  simp only [item]
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have h' : (a : ℕ) < b := hlt
    rw [min_eq_left h'.le, max_eq_right h'.le] at hθ
    simp only [min_eq_left h'.le, max_eq_right h'.le, if_pos h']
    have hc := grid_core (P := P) (pad := pad) (h := h) (y := y) true (gridR p d tr ℓ Rm) hlt b hz hθ
    simp only [if_true] at hc
    rw [← hc, e, min_eq_left hlt.le, max_eq_right hlt.le]
    have e' : ∀ θ', (gridNet P pad p d tr h ℓ y (gridR p d tr ℓ Rm)).f a b ((stC p d tr ℓ).dec z) θ' =
        rowTop (cutsG P pad p d tr h ℓ y) a b ((stC p d tr ℓ).dec z) θ' := fun θ' => if_pos hlt
    rw [e']
    rfl
  · have h' : (b : ℕ) < a := hlt
    rw [min_eq_right h'.le, max_eq_left h'.le] at hθ
    simp only [min_eq_right h'.le, max_eq_left h'.le, if_neg (not_lt.2 h'.le)]
    have hc := grid_core (P := P) (pad := pad) (h := h) (y := y) false (gridR p d tr ℓ Rm) hlt b hz hθ
    simp only [Bool.false_eq_true, if_false] at hc
    rw [← hc, e, min_eq_right hlt.le, max_eq_left hlt.le]
    have e' : ∀ θ', (gridNet P pad p d tr h ℓ y (gridR p d tr ℓ Rm)).f a b ((stC p d tr ℓ).dec z) θ' =
        rowBot (cutsG P pad p d tr h ℓ y) b a ((stC p d tr ℓ).dec z) θ' := fun θ' => if_neg (not_lt.2 hlt.le)
    rw [e']
    rfl
end ClauseBound.Alg.GridPresents
