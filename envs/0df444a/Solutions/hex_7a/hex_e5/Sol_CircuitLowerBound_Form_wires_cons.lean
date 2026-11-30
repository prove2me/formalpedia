-- Prove2me | solution 1 for CircuitLowerBound.Form.wires_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T20:21:16.160771+00:00
-- url     : https://prove2.me/submissions/a8edd93e-c6e8-4dd2-829b-8936a4203c0d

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

set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Groundwork
open CircuitLowerBound.Form
namespace CircuitLowerBound.Form
theorem _root_.solution (w : List Bool) (G : Gate) (C : Circuit) :
    wires w (G :: C) = wires (w ++ [G.op (w.getD G.in₁ false) (w.getD G.in₂ false)]) C := rfl
end CircuitLowerBound.Form
