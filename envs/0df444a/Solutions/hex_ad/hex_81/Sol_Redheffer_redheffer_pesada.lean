-- Prove2me | solution 1 for Redheffer.redheffer_pesada
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:40.31053+00:00
-- url     : https://prove2.me/submissions/d4813144-66c9-4da3-8356-0bb697f8fb05

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Theorems.hex_f3.hex_e9.Thm_Redheffer_crux_general

set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
namespace Redheffer
theorem _root_.solution (N : ℕ) :
    ((zeta (N + 1)).updateCol 0 (fun i => (i : ℤ) + 1)).det = mertens_pesada (N + 1) := by
  rw [crux_general]
  unfold murow mertens_pesada
  rw [Fin.sum_univ_eq_sum_range (fun j => (μ (j + 1) : ℤ) * ((j : ℤ) + 1))]
  apply Finset.sum_congr rfl
  intro j _; ring
end Redheffer
