-- Prove2me | solution 1 for ExplicitCost.two_pow_mul_K_le_g
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T06:16:12.524113+00:00
-- url     : https://prove2.me/submissions/26e7f914-1556-4ee5-b958-7d2931e80715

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
namespace ExplicitCost
theorem _root_.solution (x₀ j : ℕ) : 2 ^ x₀ * K x₀ j ≤ g x₀ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
end ExplicitCost
