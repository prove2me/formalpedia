-- Prove2me | solution 2 for GeneralPieces.GenF.coeff_JpV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:17:06.042689+00:00
-- url     : https://prove2.me/submissions/a0a2fcd0-00dc-4953-bc3d-533335f1e109

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a6.hex_ac.Def_GeneralPieces_GenF_Defs
import Definitions.hex_51.hex_23.Def_GeneralPieces_GenF_Coeff
import Definitions.hex_0f.hex_65.Def_GeneralPieces_GenF_Bra
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson LaurentPolynomial
theorem solution (n : ℕ) (y : ℤ) : (JpV n).coeff y = if 0 ≤ y then MvPolynomial.C (C (bet n (y + n) : ℚ)) * MvPolynomial.X (y + n).toNat else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
