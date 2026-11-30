-- Prove2me | solution 1 for GeneralPieces.Pcs.le_aFam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T23:27:53.714641+00:00
-- url     : https://prove2.me/submissions/811d2617-4fa4-4bca-bd3f-cedbe90aa58d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9c.hex_e7.Def_GeneralPieces_Ring_LemmaQ
import Definitions.hex_da.hex_3f.Def_GeneralPieces_Ring_Pieces
import Theorems.hex_d5.hex_b0.Thm_GeneralPieces_Pcs_Le_smul
import Theorems.hex_9f.hex_f5.Thm_GeneralPieces_Pcs_le_tpow
import Theorems.hex_10.hex_bb.Thm_GeneralPieces_Pcs_Le_mul
import Theorems.hex_62.hex_68.Thm_GeneralPieces_Pcs_one_eq_tpow
import Theorems.hex_86.hex_83.Thm_GeneralPieces_Pcs_wt_cons
import Theorems.hex_e3.hex_bf.Thm_GeneralPieces_Pcs_le_y
import Theorems.hex_8a.hex_f0.Thm_GeneralPieces_Pcs_aFam_zero
import Theorems.hex_d3.hex_ab.Thm_GeneralPieces_Pcs_aFam_cons
import Theorems.hex_6f.hex_bb.Thm_ClauseBound_Boson_Text_wt_cons
import Theorems.hex_3b.hex_2f.Thm_GeneralPieces_LemQ_Tri_smul


set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Pcs
open AppHalfPieces MvPolynomial Finset GeneralPieces.Ring GeneralPieces.LemQ
namespace GeneralPieces.Pcs
theorem _root_.solution (μ : Ptn) : Le (wt μ) (aFam μ) := by
  induction μ using Multiset.induction_on with
  | empty =>
    rw [aFam_zero, one_eq_tpow]
    exact le_tpow le_rfl
  | cons n μ ih =>
    rw [aFam_cons, wt_cons]
    exact ((le_y n).smul _).mul ih
end GeneralPieces.Pcs
