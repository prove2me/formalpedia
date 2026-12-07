-- Prove2me | solution 2 for GeneralPieces.GenF.pdL_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:43:19.706605+00:00
-- url     : https://prove2.me/submissions/d2fbb9d4-80d8-4004-bbaa-7bd501098189

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_51.hex_23.Def_GeneralPieces_GenF_Coeff
import Definitions.hex_dc.hex_2f.Def_GeneralPieces_GenF_Borel
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open Finset MvPowerSeries
variable {Y R : Type} [CommRing R]
theorem solution (i : Y) (L : List Y) (F : MvPowerSeries Y R) : pdL (i :: L) F = pdL L (pderiv R i F) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
