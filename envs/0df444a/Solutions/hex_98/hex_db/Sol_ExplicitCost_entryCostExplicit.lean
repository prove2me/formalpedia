-- Prove2me | solution 1 for ExplicitCost.entryCostExplicit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:42:14.876203+00:00
-- url     : https://prove2.me/submissions/1dabef97-cb7c-41be-9506-65cd8b748e2c

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ab.hex_af.Def_ExplicitCost_EntryDefs
import Definitions.hex_1e.hex_c7.Def_ExplicitCost_SameRuns
import Definitions.hex_5c.hex_a0.Def_Printed_GroupingEntry
import Definitions.hex_d0.hex_06.Def_Printed_Close
import Definitions.hex_82.hex_2f.Def_Printed_Coding
import Definitions.hex_e3.hex_fd.Def_QueryMachines_Runs
import Mathlib.Tactic
import Definitions.hex_fd.hex_2c.Def_ExplicitCost_Cost
import Theorems.hex_12.hex_10.Thm_ExplicitCost_tableQ_within_explicit
import Theorems.hex_eb.hex_7c.Thm_ExplicitCost_Sizes_sq_le_pow
import Theorems.hex_f1.hex_4b.Thm_ExplicitCost_Sizes_basic_facts
import Theorems.hex_10.hex_e3.Thm_ExplicitCost_Mirrors_mono
import Theorems.hex_64.hex_b1.Thm_ExplicitCost_Mirrors_within
import Theorems.hex_b2.hex_46.Thm_ExplicitCost_mirrors_entryData
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_5d.hex_c0.Thm_Groundwork_Prog_size_nat_le
import Theorems.hex_cd.hex_71.Thm_Groundwork_RebalanceArith_size_le
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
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
import Theorems.hex_47.hex_12.Thm_Printed_AchievedBy_mono
import Theorems.hex_9c.hex_78.Thm_Printed_abs_display_lt
import Theorems.hex_ec.hex_e4.Thm_Printed_asked_isNetworkP
import Theorems.hex_ec.hex_c6.Thm_Printed_size_netInput_le
import Theorems.hex_cb.hex_e2.Thm_Printed_stToLists
import Theorems.hex_86.hex_ab.Thm_QueryMachines_QueryMachine_Reaches_mono
import Theorems.hex_98.hex_b7.Thm_QueryMachines_QueryMachine_Runs_mono
import Theorems.hex_67.hex_cb.Thm_QueryMachines_QueryMachine_WithinFrom_mono
import Theorems.hex_73.hex_a2.Thm_QueryMachines_QueryMachine_Within_mono
import Theorems.hex_61.hex_bc.Thm_QueryMachines_QueryMachine_close_bind
import Theorems.hex_12.hex_c1.Thm_QueryMachines_QueryMachine_close_both
import Theorems.hex_35.hex_c8.Thm_QueryMachines_QueryMachine_close_branch
import Theorems.hex_de.hex_be.Thm_QueryMachines_QueryMachine_close_const
import Theorems.hex_87.hex_71.Thm_QueryMachines_QueryMachine_close_foldRange
import Theorems.hex_73.hex_a7.Thm_QueryMachines_QueryMachine_close_foldWhile
import Theorems.hex_b0.hex_35.Thm_QueryMachines_QueryMachine_close_gated
import Theorems.hex_88.hex_da.Thm_QueryMachines_QueryMachine_close_ite
import Theorems.hex_18.hex_5e.Thm_QueryMachines_QueryMachine_close_lift
import Theorems.hex_e2.hex_21.Thm_QueryMachines_QueryMachine_close_mapAsk
import Theorems.hex_ac.hex_74.Thm_QueryMachines_QueryMachine_close_mapIn
import Theorems.hex_81.hex_ff.Thm_QueryMachines_QueryMachine_close_mapOut
import Theorems.hex_65.hex_91.Thm_QueryMachines_QueryMachine_close_optBind
import Theorems.hex_10.hex_54.Thm_QueryMachines_QueryMachine_close_prodRange
import Theorems.hex_8c.hex_24.Thm_QueryMachines_QueryMachine_close_query
import Theorems.hex_bd.hex_86.Thm_QueryMachines_QueryMachine_close_subst
import Theorems.hex_06.hex_b8.Thm_QueryMachines_QueryMachine_close_sumRange
import Theorems.hex_fd.hex_05.Thm_Sat3_DecidesTM_mono
import Theorems.hex_ec.hex_f1.Thm_Sat3_InRateTM_mono
import Theorems.hex_0f.hex_20.Thm_Sat3_InTimeTM_mono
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
attribute [local simp] QueryMachines.QueryMachine.close_bind
attribute [local simp] QueryMachines.QueryMachine.close_both
attribute [local simp] QueryMachines.QueryMachine.close_branch
attribute [local simp] QueryMachines.QueryMachine.close_const
attribute [local simp] QueryMachines.QueryMachine.close_foldRange
attribute [local simp] QueryMachines.QueryMachine.close_foldWhile
attribute [local simp] QueryMachines.QueryMachine.close_gated
attribute [local simp] QueryMachines.QueryMachine.close_ite
attribute [local simp] QueryMachines.QueryMachine.close_lift
attribute [local simp] QueryMachines.QueryMachine.close_mapAsk
attribute [local simp] QueryMachines.QueryMachine.close_mapIn
attribute [local simp] QueryMachines.QueryMachine.close_mapOut
attribute [local simp] QueryMachines.QueryMachine.close_optBind
attribute [local simp] QueryMachines.QueryMachine.close_prodRange
attribute [local simp] QueryMachines.QueryMachine.close_query
attribute [local simp] QueryMachines.QueryMachine.close_subst
attribute [local simp] QueryMachines.QueryMachine.close_sumRange


section
namespace ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
namespace Sizes
end Sizes
open Sizes
private theorem factor_le {g P B : ℕ} (hg : 1 ≤ g) (hP : 1 ≤ P) (hB : 1 ≤ B) : g * g * 8 + 1 ≤ (g * (P + B)) ^ 10 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := basic_facts hg hP hB
  refine le_trans ?_ (sq_le_pow (X := g * (P + B)) (by omega))
  omega
private theorem states_le {K g P B x L sc : ℕ} (hK0 : 0 < K) (hKg : K ≤ g) (hP : 1 ≤ P) (hB : 1 ≤ B) (hx : x < K ^ g) (hL : L ≤ 2 * (g * P)) (hsc : sc ≤ (4 * g ^ 2 + 6 * g + 6) * (P + B)) :
    sc + 2 * size g + 4 * P + B + 4 + 4 * (sc + size x + size K + K * (2 * L + 2)) + 5 * (P * (2 * g / K)) + 2 * (B * (g * g)) + 3 * size (g * g) + 30 + 4 * (2 * K + 2 * g + 2) ≤ (g * (P + B)) ^ 10 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := basic_facts (hK0.trans_le hKg) hP hB
  refine le_trans ?_ (sq_le_pow (X := g * (P + B)) (by omega))
  have s1 : sc ≤ 4 * (g * g * (P + B)) + 6 * (g * (P + B)) + 6 * (P + B) := by
    have : (4 * g ^ 2 + 6 * g + 6) * (P + B) = 4 * (g * g * (P + B)) + 6 * (g * (P + B)) + 6 * (P + B) := by ring
    omega
  have s2 := size_nat_le g
  have s3 := size_nat_le K
  have s4 := size_nat_le (g * g)
  have s5 : size x ≤ g * g + 1 := by
    rw [size_nat]
    refine Nat.succ_le_succ (Nat.size_le.2 (hx.trans_le ?_))
    calc K ^ g ≤ (2 ^ g) ^ g := Nat.pow_le_pow_left (hKg.trans Nat.lt_two_pow_self.le) g
      _ = 2 ^ (g * g) := (pow_mul 2 g g).symm
  have s6 : K * (2 * L + 2) ≤ 4 * (g * g * P) + 2 * g := by
    calc K * (2 * L + 2) ≤ g * (2 * (2 * (g * P)) + 2) := Nat.mul_le_mul hKg (by omega)
      _ = 4 * (g * g * P) + 2 * g := by ring
  have s7 : P * (2 * g / K) ≤ 2 * (g * (P + B)) := by
    calc P * (2 * g / K) ≤ (P + B) * (2 * g) := Nat.mul_le_mul (by omega) (Nat.div_le_self _ _)
      _ = 2 * (g * (P + B)) := by ring
  omega
end ExplicitCost
set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
open Sizes
namespace ExplicitCost
theorem _root_.solution : EntryCostExplicit := by
  refine ⟨10, fun K g hK0 N P B τ hKg hN hτ x hx L hL hG1 hY γ Θ hΘ => ⟨?_, ?_⟩⟩
  · refine ((mirrors_entryData K g).within (tableQ_within_explicit hK0 N hN hτ x L hG1 hY γ hΘ)).mono ?_ (states_le hK0 hKg hN.P_pos hN.B_pos hx hL (size_netInput_le N hN))
    calc 2 ^ (P * (2 * g / K)) * (g * g * 8 + 1) * τ = 2 ^ (P * (2 * g / K)) * τ * (g * g * 8 + 1) := by ring
      _ ≤ 2 ^ (P * (2 * g / K)) * τ * (g * (P + B)) ^ 10 := Nat.mul_le_mul_left _ (factor_le (hK0.trans_le hKg) hN.P_pos hN.B_pos)
  · obtain ⟨-, e2, -⟩ := stToLists K L γ Θ hΘ
    exact abs_display_lt (asked_isNetworkP N hN) hK0 (hK0.trans_le hKg) x L hG1 hY γ (fun u : Fin K => if u = γ then [] else copyAt L γ u Θ) fun γ' hne => by
      simp only [if_neg hne]
      exact e2 γ' hne
end ExplicitCost
