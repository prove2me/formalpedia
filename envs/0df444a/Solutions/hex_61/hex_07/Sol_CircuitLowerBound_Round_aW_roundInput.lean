-- Prove2me | solution 1 for CircuitLowerBound.Round.aW_roundInput
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:03:36.447227+00:00
-- url     : https://prove2.me/submissions/0fef3881-0075-454d-874a-64cbcc0490dd

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_bb.hex_c5.Def_CircuitLowerBound_InterfacesPolyT
import Definitions.hex_28.hex_a2.Def_PaddedDescent_Pad
import Definitions.hex_61.hex_35.Def_ToTuring_Poly_Decode
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_24.hex_a5.Def_ToTuring_Lib_List3
import Definitions.hex_cf.hex_56.Def_ToTuring_Lib_Nat2
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Mathlib.Tactic
import Definitions.hex_9a.hex_eb.Def_CircuitLowerBound_ENP_Round
import Theorems.hex_ce.hex_d8.Thm_CircuitLowerBound_Round_drop_roundInput
import Theorems.hex_54.hex_ac.Thm_CircuitLowerBound_Round_mL_roundInput

set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Groundwork
open CircuitLowerBound.Round
namespace CircuitLowerBound.Round
theorem _root_.solution (x ans : List Bool) : aW (roundInput x ans) = ans := by
  rw [aW, mL_roundInput, List.length_range, drop_roundInput]
end CircuitLowerBound.Round
