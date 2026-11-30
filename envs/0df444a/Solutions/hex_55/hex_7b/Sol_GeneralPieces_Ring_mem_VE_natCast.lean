-- Prove2me | solution 1 for GeneralPieces.Ring.mem_VE_natCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T16:35:55.080424+00:00
-- url     : https://prove2.me/submissions/b6b19d4d-92b5-4526-ba85-1fc5ea9842d7

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_49.hex_52.Def_GeneralPieces_Ring_Bridge
import Definitions.hex_25.hex_ae.Def_ClauseBound_Part_Rec
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Definitions.hex_ac.hex_90.Def_GeneralPieces_Ring_Basic
import Theorems.hex_b0.hex_20.Thm_GeneralPieces_Ring_VE_natCast

set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Ring
open AppHalfPieces MvPolynomial Finset
namespace GeneralPieces.Ring
theorem _root_.solution (E : ℕ) (f : V) : f ∈ VE (E : ℤ) ↔ IsWeightedHomogeneous wgt f E := by
  rw [VE_natCast, mem_weightedHomogeneousSubmodule]
end GeneralPieces.Ring
