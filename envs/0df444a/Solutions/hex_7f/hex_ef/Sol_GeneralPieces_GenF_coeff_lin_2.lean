-- Prove2me | solution 2 for GeneralPieces.GenF.coeff_lin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:59.084656+00:00
-- url     : https://prove2.me/submissions/396b9d35-a081-4cb9-9bd0-08e6a565b067

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_2c.hex_11.Def_GeneralPieces_GenF_Exp
import Mathlib.Algebra.MvPolynomial.Derivation
import Definitions.hex_39.hex_db.Def_GeneralPieces_GenF_Taylor
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open Finset MvPowerSeries
variable {X A : Type} [CommRing A] [Algebra ℚ A]
omit [Algebra ℚ A]
theorem solution (b : X → A) (α : X →₀ ℕ) : coeff α (lin b) = if α.degree = 1 then ∑ v ∈ α.support, b v else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
