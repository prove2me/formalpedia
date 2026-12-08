-- Prove2me | solution 3 for ExplicitCost.K_succ_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:18:23.474424+00:00
-- url     : https://prove2.me/submissions/d21c7a69-f417-4e67-88b9-c785271c32d0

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
