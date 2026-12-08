-- Prove2me | solution 3 for GeneralPieces.GenF.Y.pderiv_rat_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:51:35.736885+00:00
-- url     : https://prove2.me/submissions/e623ea35-7e34-493e-b9c7-1c29a32c63dc

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_dc.hex_2f.Def_GeneralPieces_GenF_Borel
import Definitions.hex_4a.hex_4e.Def_GeneralPieces_GenF_NormalL
import Definitions.hex_bc.hex_9d.Def_ClauseBound_Boson_Basic
import Definitions.hex_6d.hex_11.Def_GeneralPieces_GenF_Y
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson MvPowerSeries
open GeneralPieces.GenF.Y
variable {Z R : Type} [CommRing R] [Algebra ℚ R]
theorem solution (i : Z) (q : ℚ) (F : MvPowerSeries Z R) : pderiv R i (q • F) = q • pderiv R i F := by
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
  | (try unfold pderiv; first | rfl | ring | abel | norm_num | simp_all | grind)
