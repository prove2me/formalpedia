-- Prove2me | solution 2 for SizeCircuit.length_halfAdder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:14.675015+00:00
-- url     : https://prove2.me/submissions/070eff0a-b76f-44f2-befb-07d24f0649c1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_40.hex_dd.Def_SizeCircuit_CircuitDefs
import Mathlib.Tactic
import Definitions.hex_72.hex_ee.Def_SizeCircuit_Addition
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open SizeCircuit
open Groundwork CircuitLowerBound CircuitLowerBound.Blocks
theorem solution (a u : ℕ) : (halfAdder a u).length = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
