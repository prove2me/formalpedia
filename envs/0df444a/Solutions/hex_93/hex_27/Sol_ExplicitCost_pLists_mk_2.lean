-- Prove2me | solution 2 for ExplicitCost.pLists_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:05.178666+00:00
-- url     : https://prove2.me/submissions/a153e3a9-fc0b-4315-a061-37e19343f4aa

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_97.hex_3e.Def_CountedRecursion_PatternIs
import Definitions.hex_cc.hex_62.Def_Printed_GroupingProcs
import Mathlib.Tactic
import Definitions.hex_eb.hex_67.Def_CountedRecursion_ParentNumbers
set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet ClauseBound.Alg.GridPresents Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed
variable {ρ : ℝ} {D : PiecesCounted.Data} {c x₀ K g lam B y x : ℕ} {tr : Bool} {W : ℕ → List Bool → ℤ}
theorem solution : pLists (mkParent D K g lam B tr y x) = listsOf D lam := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
