-- Prove2me | solution 1 for GeneralPieces.Half.angle_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T23:43:40.866531+00:00
-- url     : https://prove2.me/submissions/a83e8ed7-b003-441d-bc75-817a5b6bc23b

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
namespace GeneralPieces.Half
theorem _root_.solution (h i : ℕ) (a b : V) : angle h i (a + b) = angle h i a + angle h i b := by
  simp only [angle, part, map_add, smul_add, Finset.sum_add_distrib]
end GeneralPieces.Half
