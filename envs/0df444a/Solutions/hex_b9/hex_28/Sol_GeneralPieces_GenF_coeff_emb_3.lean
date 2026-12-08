-- Prove2me | solution 3 for GeneralPieces.GenF.coeff_emb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:33:37.053774+00:00
-- url     : https://prove2.me/submissions/396a2adb-783a-40de-9ebc-cb48994eddda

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
theorem solution (s : S) (y : ℤ) : (emb s).coeff y = MvPolynomial.C (s.coeff y) := by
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
  | (try unfold emb; try unfold coeff; try unfold MvPolynomial.C; first | rfl | omega | ring | norm_num | simp_all | grind)
