-- Prove2me | solution 2 for Groundwork.sum_range_eq_list
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:15.241688+00:00
-- url     : https://prove2.me/submissions/592977ea-957a-4da4-a87c-84d23390ec96

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Definitions.hex_0d.hex_26.Def_StepMachines_Prog_GridDefs
import Definitions.hex_1a.hex_22.Def_ToTuring_Poly_Digits
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.sum


set_option autoImplicit false
section
section
open Groundwork
variable {α : Type} [Enc α]
theorem solution (R : ℕ) (f : ℕ → ℕ) : ∑ q ∈ Finset.range R, f q = ((List.range R).map f).sum := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
