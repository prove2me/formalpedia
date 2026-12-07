-- Prove2me | solution 2 for GeneralPieces.Pcs.aFam_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:50:57.947237+00:00
-- url     : https://prove2.me/submissions/3052ade1-267c-4cb0-9aec-ccc9c9a338bd

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9c.hex_e7.Def_GeneralPieces_Ring_LemmaQ
import Definitions.hex_da.hex_3f.Def_GeneralPieces_Ring_Pieces
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Pcs
open AppHalfPieces MvPolynomial Finset GeneralPieces.Ring GeneralPieces.LemQ
theorem solution : aFam 0 = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
