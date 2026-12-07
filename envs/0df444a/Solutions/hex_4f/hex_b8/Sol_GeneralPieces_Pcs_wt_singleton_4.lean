-- Prove2me | solution 4 for GeneralPieces.Pcs.wt_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:33.266869+00:00
-- url     : https://prove2.me/submissions/074bec78-4c5b-44d4-ab6a-ec33a66d9ddf

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9c.hex_e7.Def_GeneralPieces_Ring_LemmaQ
import Definitions.hex_da.hex_3f.Def_GeneralPieces_Ring_Pieces
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Pcs
open AppHalfPieces MvPolynomial Finset GeneralPieces.Ring GeneralPieces.LemQ
theorem solution (k : ℕ+) : wt {k} = k := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
