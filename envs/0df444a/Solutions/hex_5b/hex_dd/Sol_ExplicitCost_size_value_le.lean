-- Prove2me | solution 1 for ExplicitCost.size_value_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:43:17.684336+00:00
-- url     : https://prove2.me/submissions/4ed8b7c8-a657-41b2-a979-425bc8256374

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_01.hex_c5.Def_ExplicitCost_GroupingDefs
import Definitions.hex_85.hex_dd.Def_ExplicitCost_GroupingSearch
import Definitions.hex_fd.hex_2c.Def_ExplicitCost_Cost
import Definitions.hex_5c.hex_a0.Def_Printed_GroupingEntry
import Definitions.hex_51.hex_ef.Def_Printed_GroupingRun
import Definitions.hex_2f.hex_4a.Def_QueryMachines_CombRuns
import Definitions.hex_04.hex_fc.Def_Value_End
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Mathlib.Tactic
import Definitions.hex_68.hex_51.Def_ExplicitCost_GroupingCall
import Theorems.hex_5a.hex_3e.Thm_ExplicitCost_abs_value_le
import Theorems.hex_57.hex_2f.Thm_ClauseBound_Alg_Level_abs_value_le
import Theorems.hex_53.hex_d8.Thm_Groundwork_Prog_abs_value_le
import Theorems.hex_cd.hex_71.Thm_Groundwork_RebalanceArith_size_le
import Theorems.hex_30.hex_8d.Thm_Groundwork_size_int
import Theorems.hex_0d.hex_ba.Thm_PaddedDescent_F_Arith_size_le
import Theorems.hex_73.hex_2d.Thm_PaddedDescent_F_Mark_InvS_size
attribute [local simp] Groundwork.size_int



set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
namespace ExplicitCost
theorem _root_.solution {g : ℕ} {N : Net g} {P B : ℕ} (h : N.Is P B) : size N.value ≤ g * P + g * B + g ^ 2 * B + 2 := by
  rw [size_int]
  refine Nat.succ_le_succ (Nat.size_le.2 ?_)
  have h1 : (N.value.natAbs : ℤ) ≤ 2 ^ (g * P + g * B + g ^ 2 * B) := by
    rw [Int.natCast_natAbs]
    exact abs_value_le h
  have h2 : N.value.natAbs ≤ 2 ^ (g * P + g * B + g ^ 2 * B) := by exact_mod_cast h1
  exact h2.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
end ExplicitCost
