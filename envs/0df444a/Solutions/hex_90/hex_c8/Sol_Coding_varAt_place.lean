-- Prove2me | solution 1 for Coding.varAt_place
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:02:44.771435+00:00
-- url     : https://prove2.me/submissions/acb0038d-78dd-4bb8-9000-6430cb32c775

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_45.hex_b9.Def_Coding_Defs
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Mathlib.Data.List.ProdSigma
import Definitions.hex_42.hex_fa.Def_Coding_OccLists
import Theorems.hex_f5.hex_b5.Thm_Coding_litAt_place
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open Coding
open Groundwork Groundwork.Prog Groundwork.Prog.Count
variable {g : ℕ} {Φ : Fml}
namespace Coding
theorem _root_.solution (h3 : ∀ C ∈ Φ, C.length ≤ 3) {o : ℕ × ℕ} (ho : o ∈ occAll Φ) : varAt 3 Φ (place o) = some (litOf Φ o).1 := by
  rw [varAt, litAt_place h3 ho]; rfl
end Coding
