-- Prove2me | solution 3 for ExplicitCost.Xi_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:17.855411+00:00
-- url     : https://prove2.me/submissions/ad7c8651-79a7-4198-9d2f-b3c167e77877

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Levels.Gen.g; try unfold Levels.Gen.K; first | rfl | omega | ring | norm_num | simp_all | grind)
