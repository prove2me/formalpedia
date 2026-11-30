-- Prove2me | solution 1 for CircuitLowerBound.Form.eval_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T20:28:56.346077+00:00
-- url     : https://prove2.me/submissions/ae257d23-0b30-4387-a80a-e95fa06465a1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_bb.hex_c5.Def_CircuitLowerBound_InterfacesPolyT
import Definitions.hex_06.hex_23.Def_ToTuring_Lib_Int
import Definitions.hex_24.hex_a5.Def_ToTuring_Lib_List3
import Definitions.hex_b1.hex_a5.Def_ToTuring_Lib_List2
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Definitions.hex_cf.hex_56.Def_ToTuring_Lib_Nat2
import Definitions.hex_5c.hex_1b.Def_ToTuring_Lib_Nat1b
import Mathlib.Tactic
import Definitions.hex_82.hex_01.Def_CircuitLowerBound_Circ_Form
import Theorems.hex_9d.hex_12.Thm_CircuitLowerBound_Form_length_wires
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Groundwork
open CircuitLowerBound.Form
namespace CircuitLowerBound.Form
theorem _root_.solution (C : Circuit) (x : List Bool) : eval C x = (wires x C).getD (x.length + C.length - 1) false := by
  rw [eval, ← length_wires, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
end CircuitLowerBound.Form
