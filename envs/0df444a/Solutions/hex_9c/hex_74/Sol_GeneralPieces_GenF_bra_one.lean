-- Prove2me | solution 1 for GeneralPieces.GenF.bra_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T22:49:17.739636+00:00
-- url     : https://prove2.me/submissions/0ec376e9-3953-46ec-8862-35cc1509a92b

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a6.hex_ac.Def_GeneralPieces_GenF_Defs
import Definitions.hex_51.hex_23.Def_GeneralPieces_GenF_Coeff
import Definitions.hex_0f.hex_65.Def_GeneralPieces_GenF_Bra
import Theorems.hex_d6.hex_79.Thm_GeneralPieces_GenF_bra_emb

set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.GenF
open GeneralPieces.Series ClauseBound.Boson LaurentPolynomial
namespace GeneralPieces.GenF
theorem _root_.solution (σ : Multiset ℕ) : bra σ 1 = if σ = 0 then 1 else 0 := by
  rw [← map_one emb, bra_emb]
end GeneralPieces.GenF
