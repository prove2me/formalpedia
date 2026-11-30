-- Prove2me | solution 1 for Coding.length_padRow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:15:29.717233+00:00
-- url     : https://prove2.me/submissions/0a6e6f0e-dc23-4d5f-8bab-90c446d399e5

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
import Theorems.hex_b4.hex_e5.Thm_Coding_length_flatMap_range
import Theorems.hex_97.hex_87.Thm_Coding_padRow_eq
import Theorems.hex_9f.hex_95.Thm_Coding_length_rowPart
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open Coding
open Finset Groundwork Groundwork.Prog Groundwork.Grid ClauseBound.Alg ClauseBound.Alg.GridNet Eight.SecNetworks Eight.ViaGrouping Eight.Level
variable {g : ℕ} {tr : Bool} {lam : ℕ}
namespace Coding
theorem _root_.solution (a : Fin (nParts g g tr)) {z : List Bool} (hz : z.length = g * ((g * g - 1) * lam)) : (padRow g tr lam a.val z).length = g * (g * g * lam) := by
  rw [padRow_eq]
  exact length_flatMap_range _ _ _ fun _ hx => length_rowPart a hz hx
end Coding
