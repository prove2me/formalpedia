-- Prove2me | solution 3 for GeneralPieces.Ring.coef_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:57:52.491531+00:00
-- url     : https://prove2.me/submissions/1868bee9-518f-4ebd-84cc-60cfe6783baf

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_02.hex_ab.Def_GeneralPieces_Ring_Defs
import Definitions.hex_1e.hex_37.Def_ClauseBound_Boson_Text
import Mathlib.RingTheory.Derivation.Lie
import Definitions.hex_49.hex_52.Def_GeneralPieces_Ring_Bridge
import Theorems.hex_c7.hex_fb.Thm_ClauseBound_Boson_Text_coef_smul

set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Ring
open AppHalfPieces MvPolynomial Finset
theorem solution (π : Ptn) (q : ℚ) (f : V) : coef π (q • f) = q * coef π f := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coef; first | rfl | ring | abel | norm_num | simp_all | grind)
