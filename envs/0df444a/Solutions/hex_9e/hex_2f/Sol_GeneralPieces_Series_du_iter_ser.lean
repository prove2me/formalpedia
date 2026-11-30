-- Prove2me | solution 1 for GeneralPieces.Series.du_iter_ser
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T19:36:16.991903+00:00
-- url     : https://prove2.me/submissions/f4cb5587-0174-4914-93a0-f89ff1e02f8a

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_01.hex_49.Def_GeneralPieces_Series_Rings
import Definitions.hex_62.hex_2b.Def_ClauseBound_Boson_Scalars
import Mathlib.RingTheory.Derivation.Basic
import Definitions.hex_93.hex_5e.Def_GeneralPieces_Series_Deriv
import Theorems.hex_ba.hex_00.Thm_GeneralPieces_Series_ser_congr
import Theorems.hex_52.hex_c6.Thm_GeneralPieces_Series_du_ser
import Theorems.hex_86.hex_14.Thm_ClauseBound_Boson_Scalars_succ_mul_choose
import Theorems.hex_f0.hex_a1.Thm_GeneralPieces_Series_cf_add
import Theorems.hex_5d.hex_db.Thm_GeneralPieces_Series_cf_neg
import Theorems.hex_c1.hex_de.Thm_GeneralPieces_Series_cf_smul
import Theorems.hex_3f.hex_52.Thm_GeneralPieces_Series_cf_sub
import Theorems.hex_50.hex_0d.Thm_GeneralPieces_Series_cf_zero
attribute [local simp] GeneralPieces.Series.cf_add
attribute [local simp] GeneralPieces.Series.cf_neg
attribute [local simp] GeneralPieces.Series.cf_smul
attribute [local simp] GeneralPieces.Series.cf_sub
attribute [local simp] GeneralPieces.Series.cf_zero



set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.Series
open LaurentPolynomial
namespace GeneralPieces.Series
theorem _root_.solution (a p q : ℕ) (c : ℤ → ℚ) :
    du^[a] (ser p q c) = ser (p + a) q fun k => (a.factorial : ℚ) * (Ring.choose (-k - (p : ℤ)) a : ℤ) * c k := by
  induction a generalizing p c with
  | zero => exact ser_congr _ _ fun k => by simp
  | succ a ih =>
    rw [Function.iterate_succ_apply, du_ser, ih, show p + 1 + a = p + (a + 1) by omega]
    refine ser_congr _ _ fun k => ?_
    have e := congrArg (Int.cast : ℤ → ℚ) (ClauseBound.Boson.Scalars.succ_mul_choose (-k - (p : ℤ)) a)
    push_cast at e
    rw [Nat.factorial_succ, show -k - ((p + 1 : ℕ) : ℤ) = -k - (p : ℤ) - 1 by push_cast; ring]
    push_cast
    linear_combination (-(a.factorial : ℚ) * c k) * e
end GeneralPieces.Series
