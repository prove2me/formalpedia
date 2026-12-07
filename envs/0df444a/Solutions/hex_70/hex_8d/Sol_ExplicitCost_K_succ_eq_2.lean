-- Prove2me | solution 2 for ExplicitCost.K_succ_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:55.417207+00:00
-- url     : https://prove2.me/submissions/6a478b51-afd6-4c06-b605-9e9ac7598a1c

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_fa.hex_3d.Def_CountedRecursion_RecursionDefs
import Definitions.hex_84.hex_80.Def_CountedRecursion_Numbers
import Mathlib.Tactic
import Definitions.hex_9f.hex_5f.Def_CountedRecursion_LevelNumbers
set_option autoImplicit false
section
section
open ExplicitCost
open Levels.Gen
theorem solution (x₀ j : ℕ) : K x₀ (j + 1) = g x₀ j ^ 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
