-- Prove2me | solution 2 for ClauseBound.Rec.CountRow.card_lab
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:49.918989+00:00
-- url     : https://prove2.me/submissions/a2b0bee7-0a72-4bbe-92c4-95b3c4b338c4

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_92.hex_d8.Def_ClauseBound_Rec_Blocks
import Definitions.hex_34.hex_49.Def_ClauseBound_Rec_Tail
import Definitions.hex_d8.hex_24.Def_ClauseBound_Rec_CountRow
set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Rec
open Finset Polynomial Pieces
open ClauseBound.Rec.CountRow
variable {n h : ℕ}
theorem solution (n : ℕ) : Fintype.card (Lab n) = 4 ^ n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
