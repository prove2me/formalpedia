-- Prove2me | solution 1 for P2M_Coding_nodeG_lt__a7e270dc1ce1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T03:06:44.717075+00:00
-- url     : https://prove2.me/submissions/b5afc420-93f3-4b0d-b20b-1a43fe7be2ab

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_b1.hex_71.Def_Coding_GridDefs
import Definitions.hex_42.hex_fa.Def_Coding_OccLists
import Definitions.hex_35.hex_4d.Def_StepMachines_Math_CodeMore
import Definitions.hex_35.hex_4d.Def_StepMachines_Math_CodeMore
import Definitions.hex_34.hex_d5.Def_PaddedDescent_F_Table
import Definitions.hex_1c.hex_46.Def_Eight_SecLevel_GridWords
import Mathlib.Tactic.Ring
import Definitions.hex_f1.hex_45.Def_Coding_Grid
import Theorems.hex_b3.hex_bd.Thm_Coding_nMemb_self
import Theorems.hex_20.hex_03.Thm_ClauseBound_Alg_GridNet_nodeG_lt
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
section
open Coding
open Finset Groundwork Groundwork.Prog Groundwork.Grid ClauseBound.Alg ClauseBound.Alg.GridNet Eight.SecNetworks Eight.ViaGrouping Eight.Level
variable {g : ℕ} {tr : Bool} {lam : ℕ}
namespace Coding
theorem _root_.solution (a : Fin (nParts g g tr)) {x : ℕ} (hx : x < g) : nodeG g tr a.val x < g * g := nodeG_lt tr a.2 (by rw [nMemb_self]; exact hx)
end Coding
