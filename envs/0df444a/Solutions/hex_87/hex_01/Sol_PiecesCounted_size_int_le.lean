-- Prove2me | solution 1 for PiecesCounted.size_int_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T02:47:20.50678+00:00
-- url     : https://prove2.me/submissions/51d08545-44aa-40b8-b2df-610be67b19bf

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9a.hex_9e.Def_PiecesCounted_Basic
import Definitions.hex_07.hex_a1.Def_GeneralPieces_DefGenPieces_Conv
import Mathlib.Tactic
import Definitions.hex_3d.hex_35.Def_PiecesCounted_Sizes
import Theorems.hex_cd.hex_71.Thm_Groundwork_RebalanceArith_size_le
import Theorems.hex_30.hex_8d.Thm_Groundwork_size_int
attribute [local simp] Groundwork.size_int



set_option autoImplicit false
section
section
open PiecesCounted
open Finset Groundwork Groundwork.Prog
namespace PiecesCounted
theorem _root_.solution {z : ℤ} {X : ℕ} (h : |z| < 2 ^ X) : size z ≤ X + 1 := by
  have h1 : (z.natAbs : ℤ) < 2 ^ X := by rw [Int.natCast_natAbs]; exact h
  have h2 : z.natAbs < 2 ^ X := by exact_mod_cast h1
  have := Nat.size_le.2 h2
  rw [size_int]
  omega
end PiecesCounted
