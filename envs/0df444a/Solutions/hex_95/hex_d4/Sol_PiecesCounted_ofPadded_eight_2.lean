-- Prove2me | solution 2 for PiecesCounted.ofPadded_eight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:56:40.981715+00:00
-- url     : https://prove2.me/submissions/76cf1265-1022-4fcb-9978-9d57e3dd5f38

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ef.hex_a5.Def_PiecesCounted_Padded
import Definitions.hex_ee.hex_54.Def_PiecesCounted_PaddedData
import Definitions.hex_3d.hex_35.Def_PiecesCounted_Sizes
import Definitions.hex_87.hex_28.Def_PiecesFromEightSquares_LemPieces
import Mathlib.Tactic
import Definitions.hex_0a.hex_a8.Def_PiecesCounted_EightSquare
set_option autoImplicit false
section
section
open PiecesCounted
open Finset Groundwork Groundwork.Prog ClauseBound.Alg
theorem solution (c : ℕ) : ofPadded Eight.eightF Eight.A c (fun _ => 0) = ofPadded Eight.eightF Eight.A 0 fun _ => 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
