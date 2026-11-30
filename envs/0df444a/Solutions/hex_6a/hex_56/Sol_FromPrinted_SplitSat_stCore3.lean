-- Prove2me | solution 1 for FromPrinted.SplitSat.stCore3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:10:55.393234+00:00
-- url     : https://prove2.me/submissions/8256a913-d43c-4856-95d9-17fbbe49c69e

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2c.hex_67.Def_FromPrinted_SatDefs
import Definitions.hex_bb.hex_4e.Def_Printed_End
import Definitions.hex_62.hex_bc.Def_Printed_Count
import Definitions.hex_0d.hex_c8.Def_SplitSat_Leaf
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
import Definitions.hex_b7.hex_1c.Def_Enumerate_Enumeration
import Definitions.hex_27.hex_15.Def_Exits_Poly
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_a2.hex_58.Def_WidthK_Top_Poly
import Mathlib.Tactic
import Definitions.hex_8e.hex_7e.Def_FromPrinted_Core
import Theorems.hex_cf.hex_7c.Thm_FromPrinted_SplitSat_core3_polyTimeSteps
import Theorems.hex_ec.hex_27.Thm_FromPrinted_SplitSat_core3_decides
import Theorems.hex_c5.hex_8a.Thm_Exits_stDecides
import Theorems.hex_c5.hex_e1.Thm_Printed_stDecides


set_option autoImplicit false
section
section
open Groundwork Groundwork.Prog Groundwork.Stepped Groundwork.Sparsify WidthK.Prog UniformInK Paper CountKSat Eight Eight.ViaGrouping GraphProblems SplitSat
open FromPrinted FromPrinted.SplitSat
namespace FromPrinted.SplitSat
theorem _root_.solution : StCore3 := fun _ hδ => by
  obtain ⟨ℓ, τ, -, h⟩ := Printed.stDecides _ hδ
  exact ⟨ℓ, τ, core3_polyTimeSteps ℓ τ, core3_decides h⟩
end FromPrinted.SplitSat
