-- Prove2me | solution 1 for FromPrinted.SplitCount.stStepOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:47:45.091006+00:00
-- url     : https://prove2.me/submissions/e6e676c9-c142-46df-9d04-70125209578b

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7d.hex_61.Def_FromPrinted_CountDefs
import Definitions.hex_bb.hex_4e.Def_Printed_End
import Definitions.hex_e8.hex_41.Def_SplitCount_StepOne
import Definitions.hex_06.hex_0b.Def_SplitCount_Main
import Definitions.hex_13.hex_51.Def_SplitCount_Tree
import Definitions.hex_c1.hex_d5.Def_SplitCount_Suffices
import Definitions.hex_c5.hex_80.Def_SplitCount_Cert
import Definitions.hex_fd.hex_df.Def_SplitCount_Host
import Definitions.hex_a9.hex_69.Def_CountKSat_Host
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_75.hex_6e.Def_CountKSat_EndLemmas
import Definitions.hex_aa.hex_6c.Def_Eight_SecPseudocode_Levels
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Mathlib.Tactic
import Definitions.hex_d9.hex_49.Def_FromPrinted_Count
import Theorems.hex_32.hex_04.Thm_FromPrinted_SplitCount_stComputesZ
import Theorems.hex_cf.hex_3e.Thm_FromPrinted_SplitCount_stFirstLine
import Theorems.hex_e3.hex_40.Thm_FromPrinted_SplitCount_stCountIsNetworkMachine
import Theorems.hex_df.hex_cf.Thm_CountKSat_EndLemmas_CountsTM_mono
import Theorems.hex_12.hex_fb.Thm_Exits_stClique
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_32.hex_63.Thm_P2M_ClauseBound_ParityChecks_Params_Big_hA__29d1a60c342c
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono
import Theorems.hex_5d.hex_a1.Thm_Paper_levelK_ge
import Theorems.hex_47.hex_12.Thm_Printed_AchievedBy_mono
import Theorems.hex_e3.hex_42.Thm_Printed_stClique
import Theorems.hex_86.hex_ab.Thm_QueryMachines_QueryMachine_Reaches_mono
import Theorems.hex_98.hex_b7.Thm_QueryMachines_QueryMachine_Runs_mono
import Theorems.hex_67.hex_cb.Thm_QueryMachines_QueryMachine_WithinFrom_mono
import Theorems.hex_73.hex_a2.Thm_QueryMachines_QueryMachine_Within_mono
import Theorems.hex_fd.hex_05.Thm_Sat3_DecidesTM_mono
import Theorems.hex_ec.hex_f1.Thm_Sat3_InRateTM_mono
import Theorems.hex_0f.hex_20.Thm_Sat3_InTimeTM_mono
import Theorems.hex_fe.hex_a5.Thm_SplitCount_stComputesZ
import Theorems.hex_2f.hex_d5.Thm_SplitCount_stCountIsNetworkMachine
import Theorems.hex_cc.hex_42.Thm_SplitCount_stStepOneFor


set_option autoImplicit false
section
section
open SplitCount
open FromPrinted FromPrinted.SplitCount
open Groundwork Groundwork.Prog Paper CountKSat Eight Eight.ViaGrouping Occ
open scoped NNReal
namespace FromPrinted.SplitCount
theorem _root_.solution : StStepOne := by
  intro δ' h0 h1 ℓ hK hE
  obtain ⟨-, Cc, hC⟩ := Printed.stClique ℓ
  obtain ⟨A, hA⟩ := stComputesZ δ' h0 h1 (levelK ℓ) (Printed.CLIQUE ℓ) Cc ((by norm_num : 2 ≤ 64).trans (levelK_ge ℓ)) hK (hC.mono hE)
  obtain ⟨A', hA'⟩ := stFirstLine _ δ' A hA
  rw [← stCountIsNetworkMachine ℓ] at hA'
  exact stStepOneFor (Printed.COUNT ℓ) δ' A' h0.le hA'
end FromPrinted.SplitCount
