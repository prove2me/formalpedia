-- Prove2me | solution 2 for Eight.bxor_bit3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:35.489982+00:00
-- url     : https://prove2.me/submissions/3253d561-0f53-4b4b-b7af-76b366b08a80

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f6.hex_52.Def_EightSquareStatement
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_7c.hex_66.Def_Eight_SecCrossing_Identity
set_option autoImplicit false
section
section
open Eight
open Finset
theorem solution (p q : Block) : (bxor p q).2.2 = (p.2.2 ^^ q.2.2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
