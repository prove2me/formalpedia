-- Prove2me | solution 2 for GeneralPieces.GenF.constantCoeff_braW
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:01:34.174591+00:00
-- url     : https://prove2.me/submissions/75a4ecb3-ca92-4a4b-98ed-584e5128b6ab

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
theorem solution (σ : Multiset ℕ) (w : W) : MvPowerSeries.constantCoeff (braW σ w) = bra σ (MvPowerSeries.constantCoeff w) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
