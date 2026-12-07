-- Prove2me | solution 2 for ExplicitCost.Xi_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:37:21.176148+00:00
-- url     : https://prove2.me/submissions/1f1b1b47-cb00-463d-9a10-8d5ee940d4f2

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_62.hex_6e.Def_CountedRecursion_SolverPattern
import Mathlib.Tactic
import Definitions.hex_3f.hex_f5.Def_CountedRecursion_Meets
set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed
variable {ρ : ℝ} {c x₀ l lam B j : ℕ}
theorem solution (x₀ j u v : ℕ) : Xi (Levels.Gen.g x₀ j) u v = Levels.Gen.K x₀ (j + 1) * (u + v) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
