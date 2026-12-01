-- Prove2me | solution 1 for Redheffer.redheffer_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:01.814899+00:00
-- url     : https://prove2.me/submissions/1d397e8a-bbd9-4789-ab48-54e91a01eac4

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer

set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
set_option maxRecDepth 4000
namespace Redheffer
theorem _root_.solution (N : ℕ) :
    redheffer (N + 1) = (zeta (N + 1)).updateCol 0 (fun _ => 1) := by
  ext i j
  rw [Matrix.updateCol_apply]
  by_cases hj : j = 0
  · subst hj; rw [if_pos rfl]; simp only [redheffer, Fin.val_zero, true_or, if_true]
  · rw [if_neg hj]
    have hj0 : (j : ℕ) ≠ 0 := fun hh => hj (Fin.ext (by simpa using hh))
    simp only [redheffer, zeta, hj0, false_or]
end Redheffer
