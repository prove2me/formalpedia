-- Prove2me | solution 1 for Occ.twoPowFree_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:23:54.84293+00:00
-- url     : https://prove2.me/submissions/58fbeb55-8f08-4a9d-abc1-c3327f8a8765

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_48.hex_6d.Def_Occ_Defs
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_a0.hex_ad.Def_VariableBound_Paper_Rename_Math
import Definitions.hex_24.hex_a5.Def_ToTuring_Lib_List3
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Definitions.hex_06.hex_23.Def_ToTuring_Lib_Int
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Definitions.hex_2a.hex_c1.Def_Occ_Main
import Theorems.hex_c6.hex_56.Thm_Occ_free_unary
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_db.hex_bb.Thm_Groundwork_PolyT_two_pow
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open Occ
open Groundwork Groundwork.Prog CountKSat
namespace Occ
theorem _root_.solution : PolyT fun q : (List Unit × Fml) × ℤ => 2 ^ (q.1.1.length - numOcc q.1.2) :=
  PolyT.two_pow free_unary
end Occ
