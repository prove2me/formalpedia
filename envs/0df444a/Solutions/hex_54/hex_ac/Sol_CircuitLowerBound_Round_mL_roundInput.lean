-- Prove2me | solution 1 for CircuitLowerBound.Round.mL_roundInput
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:55:45.439445+00:00
-- url     : https://prove2.me/submissions/959fdbd7-2dd0-4a50-8575-fe0de5f083f6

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
import Theorems.hex_99.hex_a7.Thm_CircuitLowerBound_Round_length_roundInput
import Theorems.hex_2e.hex_c3.Thm_CircuitLowerBound_Round_getD_even
import Theorems.hex_05.hex_c0.Thm_CircuitLowerBound_Round_getD_end
import Theorems.hex_7a.hex_5d.Thm_CircuitLowerBound_Round_takeWhile_range
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Groundwork
open CircuitLowerBound.Round
namespace CircuitLowerBound.Round
theorem _root_.solution (x ans : List Bool) : mL (roundInput x ans) = List.range x.length :=
  takeWhile_range (fun i hi => getD_even x ans i hi) (getD_end x ans) (by rw [length_roundInput]; omega)
end CircuitLowerBound.Round
