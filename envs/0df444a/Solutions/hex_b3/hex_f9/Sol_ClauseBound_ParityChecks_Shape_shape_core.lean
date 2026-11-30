-- Prove2me | solution 1 for ClauseBound.ParityChecks.Shape.shape_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:47:54.313496+00:00
-- url     : https://prove2.me/submissions/6dc27cfc-8017-44a6-b8e7-5388e4216e48

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_5f.hex_a9.Def_ClauseBound_ParityChecks_ProgDefs
import Definitions.hex_15.hex_08.Def_ClauseBound_ParityChecks_Shape
import Theorems.hex_98.hex_f0.Thm_ClauseBound_ParityChecks_Shape_occ_eq
import Theorems.hex_8d.hex_e5.Thm_ClauseBound_ParityChecks_Shape_hasV_eq_false
import Theorems.hex_5a.hex_71.Thm_ClauseBound_ParityChecks_Shape_length_filter_eq_card
import Theorems.hex_55.hex_dc.Thm_ClauseBound_ParityChecks_Shape_getD_lt
import Theorems.hex_64.hex_53.Thm_ClauseBound_ParityChecks_Shape_wfL
import Theorems.hex_20.hex_83.Thm_ClauseBound_ParityChecks_Shape_occ_incL_le_of_lt
import Theorems.hex_5a.hex_2b.Thm_ClauseBound_ParityChecks_Shape_occ_incL_le_of_ge
import Theorems.hex_60.hex_71.Thm_ClauseBound_ParityChecks_Shape_length_incL_le
import Theorems.hex_bc.hex_16.Thm_ClauseBound_ParityChecks_Shape_le_mul_LD
import Theorems.hex_cb.hex_b5.Thm_Groundwork_DecodeK_IsKCNF_length_le
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_f6.hex_ab.Thm_Groundwork_PolyT_filter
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
import Theorems.hex_85.hex_8d.Thm_Sat3_Is3CNF_length_le
attribute [local fun_prop] Groundwork.PolyT.filter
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
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.Shape
open Finset Groundwork.Prog PaddedDescent.F.Mark _root_.ParityChecks ClauseBound.ParityChecks
variable {k n Δ : ℕ} {q : Par} {ψ : Fml} {Lam : List Chk} {j : ℕ}
namespace ClauseBound.ParityChecks.Shape
theorem _root_.solution (hm : ψ.length = q.m) (hnb : 1 ≤ q.nb) (h3 : q.m ≤ Δ * n) (h4 : q.m ≤ 2 * Δ * LD Δ * q.nb) (hψ : WfL k n [ψ])
    (hocc : ∀ v, (occ ψ v).length ≤ Δ) (hj : j ≤ q.r) (hL : ∀ L ∈ Lam, L.Nodup ∧ ∀ x ∈ L, x < q.m) (hT : Tent q (lam q.m Lam)) (e : ℕ) :
    WfL (k + 1) (n + q.r) [ψ, incL n ψ Lam j, ψ.drop e] ∧
      (∀ v, (occ [ψ, incL n ψ Lam j, ψ.drop e].flatten v).length ≤
        max (Δ * (2 + (Nat.clog 2 (16 * q.m) + 3 * q.r / (2 * q.nb) + 1))) (Nat.clog 2 (16 * q.r) + 3 * q.m / (2 * q.nb))) ∧
      [ψ, incL n ψ Lam j, ψ.drop e].flatten.length ≤ blkOL Δ * (n + q.r + 1) := by
  have hfl : [ψ, incL n ψ Lam j, ψ.drop e].flatten = ψ ++ (incL n ψ Lam j ++ ψ.drop e) := by simp
  refine ⟨wfL hm hψ hj hL e, fun v => ?_, ?_⟩
  · rw [hfl, occ_eq, List.filter_append, List.filter_append, List.length_append, List.length_append, ← occ_eq, ← occ_eq, ← occ_eq]
    have hd : (occ (ψ.drop e) v).length ≤ (occ ψ v).length := ((List.drop_sublist e ψ).filter _).length_le
    rcases Nat.lt_or_ge v n with hv | hv
    · refine le_trans ?_ (le_max_left _ _)
      have h1 := occ_incL_le_of_lt hm hnb (hocc v) hj hL hT hv
      have h2 := hocc v
      rw [Nat.mul_add]
      omega
    · refine le_trans ?_ (le_max_right _ _)
      have h1 := occ_incL_le_of_ge hψ hnb hj hL hT hv
      have h2 : (occ ψ v).length = 0 := by
        rw [occ_eq, length_filter_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _
        rw [hasV_eq_false (getD_lt hψ x) hv]
        exact Bool.false_ne_true
      omega
  · rw [hfl, List.length_append, List.length_append, List.length_drop, hm]
    have h1 := length_incL_le (n := n) (ψ := ψ) hnb h4 hj hL hT
    have h2 : Δ * n ≤ Δ * LD Δ * n := Nat.mul_le_mul_right n (le_mul_LD Δ)
    have h5 : blkOL Δ * (n + q.r + 1) =
        2 * (Δ * n) + 16 * (Δ * LD Δ * n) + 16 * Δ * LD Δ * q.r + (2 * Δ * (q.r + 1) + 16 * Δ * LD Δ + (n + q.r + 1)) := by
      unfold blkOL
      ring
    rw [h5]
    omega
end ClauseBound.ParityChecks.Shape
