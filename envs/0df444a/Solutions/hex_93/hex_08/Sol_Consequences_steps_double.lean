-- Prove2me | solution 1 for Consequences.steps_double
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:29:47.355516+00:00
-- url     : https://prove2.me/submissions/42819313-4f5f-4b75-8ef7-9b466dbe52d3

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_24.hex_0f.Def_Consequences_Defs
import Definitions.hex_06.hex_0b.Def_SplitCount_Main
import Definitions.hex_65.hex_05.Def_SizeCircuit_Main
import Definitions.hex_2e.hex_db.Def_Complement_Readers
import Definitions.hex_e9.hex_11.Def_Eight_ViaGrouping_CorGraph
import Definitions.hex_f4.hex_16.Def_GraphProblems_Read
import Definitions.hex_e7.hex_49.Def_GraphProblems_Sets
import Definitions.hex_bf.hex_07.Def_GraphProblems_Cert
import Definitions.hex_be.hex_2d.Def_GraphProblems_SetTM
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Definitions.hex_89.hex_21.Def_Consequences_Sets

set_option autoImplicit false
section
section
open Consequences
open Groundwork Groundwork.Prog CountKSat GraphProblems Paper Eight Eight.ViaGrouping SplitCount SizeCircuit Complement
namespace Consequences
theorem _root_.solution (c : ℕ) {x : ℝ} (hx : 0 ≤ x) : (c : ℝ) * x ≤ ((2 * c : ℕ) : ℝ) * x := by
  refine mul_le_mul_of_nonneg_right ?_ hx
  exact_mod_cast (by omega : c ≤ 2 * c)
end Consequences
