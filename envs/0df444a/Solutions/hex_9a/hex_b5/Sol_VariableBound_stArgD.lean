-- Prove2me | solution 1 for VariableBound.stArgD
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T06:48:20.951408+00:00
-- url     : https://prove2.me/submissions/a2e7ab61-b1c8-4a10-87f4-1c56549be9eb

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_50.hex_a3.Def_VariableBound_Top_ArithDefs
import Definitions.hex_03.hex_0b.Def_UniformInK_Top_ArithNat
import Definitions.hex_30.hex_3b.Def_ClauseBound_ParityChecks_ArithAux
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_de.hex_74.Def_ClauseBound_TopN_Budget
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_63.hex_44.Def_VariableBound_Top_ArithNat
import Theorems.hex_e0.hex_5c.Thm_VariableBound_ArithNat_argD_le
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
section
open VariableBound
namespace VariableBound
theorem _root_.solution (hB : Net.StBounds) : StArgD := fun _ _ _ _ _ hkβ hbD hK hn17 hlt hD => ArithNat.argD_le hB hkβ hbD hK hn17 hlt hD
end VariableBound
