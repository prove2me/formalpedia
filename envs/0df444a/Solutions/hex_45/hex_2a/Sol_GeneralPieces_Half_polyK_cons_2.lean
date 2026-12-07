-- Prove2me | solution 2 for GeneralPieces.Half.polyK_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:12:12.983575+00:00
-- url     : https://prove2.me/submissions/6ee18a55-6cb6-4d52-b5ff-a2bb1b6cf67e

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_19.hex_a4.Def_GeneralPieces_Ring_Op
import Definitions.hex_90.hex_13.Def_ClauseBound_Boson_HalfList
import Definitions.hex_10.hex_a4.Def_GeneralPieces_Half_List
set_option autoImplicit false
section
section
open GeneralPieces
open AppHalfPieces MvPolynomial Finset GeneralPieces.Ring
open GeneralPieces.Half
theorem solution (k : ℤ × List ℕ → ℚ) (c : ℤ × List ℕ) (A : ClauseBound.Boson.FA) : polyK k (c :: A) = k c • tpow (ptn c.2) + polyK k A := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
