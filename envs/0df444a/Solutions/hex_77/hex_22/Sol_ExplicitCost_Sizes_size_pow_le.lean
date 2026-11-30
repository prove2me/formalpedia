-- Prove2me | solution 1 for ExplicitCost.Sizes.size_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T06:17:25.183928+00:00
-- url     : https://prove2.me/submissions/ee1f77b1-bf02-488b-a995-95a015641001

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_01.hex_c5.Def_ExplicitCost_GroupingDefs
import Definitions.hex_77.hex_fb.Def_ExplicitCost_GroupingNumbers
import Definitions.hex_fd.hex_2c.Def_ExplicitCost_Cost
import Definitions.hex_5c.hex_a0.Def_Printed_GroupingEntry
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Definitions.hex_3d.hex_6b.Def_Exits_Runs
import Definitions.hex_7a.hex_2b.Def_Exits_Tested
import Definitions.hex_83.hex_8b.Def_Eight_ViaGrouping_Search
import Mathlib.Tactic
import Definitions.hex_85.hex_dd.Def_ExplicitCost_GroupingSearch
import Theorems.hex_cd.hex_71.Thm_Groundwork_RebalanceArith_size_le
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_6a.hex_ca.Thm_Groundwork_size_nat
import Theorems.hex_0d.hex_ba.Thm_PaddedDescent_F_Arith_size_le
import Theorems.hex_73.hex_2d.Thm_PaddedDescent_F_Mark_InvS_size
attribute [local simp] Groundwork.size_nat



set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
open ExplicitCost.Sizes
namespace ExplicitCost.Sizes
theorem _root_.solution {K g : ℕ} (hKg : K ≤ g) : size (K ^ g) ≤ g * g + 2 := by
  rw [size_nat]
  refine Nat.succ_le_succ (Nat.size_le.2 ?_)
  calc K ^ g ≤ (2 ^ g) ^ g := Nat.pow_le_pow_left (hKg.trans Nat.lt_two_pow_self.le) g
    _ = 2 ^ (g * g) := (pow_mul 2 g g).symm
    _ < 2 ^ (g * g + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
end ExplicitCost.Sizes
