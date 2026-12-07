-- Prove2me | solution 2 for VariableBound.Fld.Quot.bitsW_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:11:56.272642+00:00
-- url     : https://prove2.me/submissions/d71c8192-a198-4a1f-a57a-9490507dd830

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_59.hex_83.Def_VariableBound_Field_Alg
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Definitions.hex_fc.hex_6a.Def_VariableBound_Field_Quot
set_option autoImplicit false
section
section
open VariableBound VariableBound.Fld
open Polynomial
open VariableBound.Fld.Quot
theorem solution (g : List Bool) (p : (ZMod 2)[X]) (i : Fin g.length) : bitsW g (AdjoinRoot.mk (modP g) p) i = (p %ₘ modP g).coeff i.val := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
