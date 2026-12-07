-- Prove2me | solution 3 for GeneralPieces.Pcs.wt_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:42:37.048437+00:00
-- url     : https://prove2.me/submissions/b6bf0c30-52e7-4c6e-b9be-3d88d861b826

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
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
