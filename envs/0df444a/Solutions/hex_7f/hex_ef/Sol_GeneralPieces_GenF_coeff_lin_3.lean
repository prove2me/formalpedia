-- Prove2me | solution 3 for GeneralPieces.GenF.coeff_lin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:10.90094+00:00
-- url     : https://prove2.me/submissions/0bbfbb41-68ed-4970-8fcf-58ed40b056a9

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coeff; try unfold lin; try unfold degree; first | rfl | omega | ring | norm_num | simp_all | grind)
