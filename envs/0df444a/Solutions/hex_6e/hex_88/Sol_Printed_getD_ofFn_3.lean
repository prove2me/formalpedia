-- Prove2me | solution 3 for Printed.getD_ofFn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:11:12.206993+00:00
-- url     : https://prove2.me/submissions/d4cd8c92-ea0f-4a4e-ba0d-23746b0e7a02

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d0.hex_06.Def_Printed_Close
import Definitions.hex_82.hex_2f.Def_Printed_Coding
import Definitions.hex_a4.hex_67.Def_Printed_Achievable
import Definitions.hex_06.hex_e7.Def_Eight_ViaGrouping_Display
import Mathlib.Tactic
import Definitions.hex_5c.hex_a0.Def_Printed_GroupingEntry
import Theorems.hex_09.hex_8c.Thm_Eight_Fact_getD_ofFn
import Theorems.hex_dd.hex_d0.Thm_Eight_MulOut_getD_ofFn
import Theorems.hex_0e.hex_87.Thm_Groundwork_Prog_NetE_getD_ofFn

set_option autoImplicit false
section
section
open Printed
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping QueryMachines QueryMachines.QueryMachine
theorem solution {α : Type} {g : ℕ} (f : Fin g → α) (a : Fin g) (d : α) : (List.ofFn f).getD a.val d = f a := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold List.ofFn; try unfold getD; try unfold a.val; first | rfl | omega | ring | norm_num | simp_all | grind)
