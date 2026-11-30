-- Prove2me | solution 1 for Given.stFormulaGiven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:00:51.000819+00:00
-- url     : https://prove2.me/submissions/34d307c4-89db-4400-a9de-25d019c05298

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_60.hex_85.Def_GivenStatement
import Definitions.hex_95.hex_10.Def_Printed_LevelFrom
import Definitions.hex_62.hex_bc.Def_Printed_Count
import Mathlib.Tactic
import Definitions.hex_f8.hex_42.Def_Given_Networks
import Theorems.hex_ed.hex_c1.Thm_Given_ofProcs_poly
import Theorems.hex_76.hex_2c.Thm_Eight_ViaGrouping_satProcs_keepsP
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_29.hex_22.Thm_Printed_formulaProcs_keeps
import Theorems.hex_9f.hex_eb.Thm_Printed_formula_isNetwork
attribute [local fun_prop] Groundwork.PolyT.const



set_option autoImplicit false
section
section
open Given
open Finset Groundwork Groundwork.Prog Groundwork.Prog.Count Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines QueryMachines.QueryMachine Printed
variable {Q A C : Type}
namespace Given
theorem _root_.solution : StFormulaGiven := fun g hg k Φ =>
  ⟨formula_isNetwork hg k Φ, ofProcs_poly _ (formulaProcs_keeps g k) (satProcs_keepsP g k).P (Unary.const 1)⟩
end Given
