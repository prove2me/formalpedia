-- Prove2me | solution 2 for GeneralPieces.ThmHalfPieces.card_ptnsZ
-- status  : ACCEPTED   (prove)
-- author  : @nonlocally
-- created : 2026-11-05T00:30:40.084348+00:00
-- url     : https://prove2.me/submissions/1c281fda-6d24-4085-8933-c90d825da715

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_82.hex_0a.Def_GeneralPieces_Ring_Bits
import Definitions.hex_f6.hex_b4.Def_ClauseBound_Boson_Final
import Definitions.hex_5c.hex_51.Def_GeneralPieces_Ring_ThmHalfPieces
import Theorems.hex_59.hex_65.Thm_GeneralPieces_Ring_card_ptns
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.ThmHalfPieces
open AppHalfPieces Finset GeneralPieces.Ring GeneralPieces.Sizes GeneralPieces.Lex
variable {lam h : ℕ} {mu : Pieces.Bits lam → Ptn}

theorem solution (m : ℤ) : #(ptnsZ m) = pZ m := by
  unfold ptnsZ pZ
  split_ifs
  · exact card_ptns _
  · exact card_empty
