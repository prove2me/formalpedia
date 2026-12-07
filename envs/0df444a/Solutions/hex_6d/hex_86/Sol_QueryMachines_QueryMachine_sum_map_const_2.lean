-- Prove2me | solution 2 for QueryMachines.QueryMachine.sum_map_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:30.786938+00:00
-- url     : https://prove2.me/submissions/31f77626-d6ed-47d8-b2cc-6181eff2a9bd

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a5.hex_82.Def_QueryMachines_Kernel
import Definitions.hex_8d.hex_f5.Def_StepMachines_Prog_Stepped
import Mathlib.Tactic
import Definitions.hex_e3.hex_fd.Def_QueryMachines_Runs
set_option autoImplicit false
section
section
open QueryMachines QueryMachines.QueryMachine
open Groundwork
variable {Q A Q' A' C α β : Type}
theorem solution (L : List Q) (t : ℕ) : (L.map fun _ => t).sum = L.length * t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
