-- Prove2me | solution 3 for GeneralPieces.Half.polyK_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:09:12.728308+00:00
-- url     : https://prove2.me/submissions/73c3b217-ba90-4302-878f-f523ad71fb5c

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
  | (try unfold tpow; try unfold ptn; try unfold polyK; first | rfl | omega | ring | norm_num | simp_all | grind)
