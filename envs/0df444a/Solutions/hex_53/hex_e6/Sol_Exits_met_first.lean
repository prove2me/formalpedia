-- Prove2me | solution 1 for Exits.met_first
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:26:01.786873+00:00
-- url     : https://prove2.me/submissions/20748db7-b5b0-4480-b7b2-7495458380c1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4b.hex_2f.Def_Exits_Defs
import Definitions.hex_7a.hex_2b.Def_Exits_Tested
import Theorems.hex_d9.hex_8d.Thm_Exits_tested_nil
import Theorems.hex_9f.hex_55.Thm_Exits_tested_cons_of_pass
import Theorems.hex_e7.hex_84.Thm_Exits_tested_cons_of_fail
import Theorems.hex_f5.hex_74.Thm_Exits_met_nil
import Theorems.hex_72.hex_fd.Thm_Exits_met_cons_of_stop
import Theorems.hex_6e.hex_16.Thm_Exits_met_cons_of_go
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
open Exits
open Groundwork Groundwork.Stepped
variable {α β γ τ ν : Type}
namespace Exits
theorem _root_.solution (p : β → Bool) (v : ℕ → β) (a : α) (l : List ℕ) :
    met (fun c (x : α × ℕ) => rangeG (firstG p) c x (v x.2)) Option.isSome none (l.map fun y => (a, y)) = (tested (fun y => p (v y)) l).map fun y => (a, y) := by
  induction l with
  | nil => rw [tested_nil]; exact met_nil _ _ _
  | cons y l ih =>
    cases hy : p (v y) with
    | true =>
      rw [tested_cons_of_pass (v := fun y => p (v y)) (x := y) hy, List.map_cons]
      exact met_cons_of_stop (by simp [rangeG, firstG, hy]) _
    | false =>
      have e : rangeG (firstG p) none (a, y) (v y) = none := by simp [rangeG, firstG, hy]
      have e2 : met (fun c (x : α × ℕ) => rangeG (firstG p) c x (v x.2)) Option.isSome none ((a, y) :: l.map fun y => (a, y))
          = (a, y) :: met (fun c (x : α × ℕ) => rangeG (firstG p) c x (v x.2)) Option.isSome (rangeG (firstG p) none (a, y) (v y)) (l.map fun y => (a, y)) :=
        met_cons_of_go (by simp [rangeG, firstG, hy]) _
      rw [tested_cons_of_fail (v := fun y => p (v y)) (x := y) hy, List.map_cons, List.map_cons, e2, e, ih]
end Exits
