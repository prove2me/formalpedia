-- Prove2me | solution 1 for Redheffer.range_a_Icc2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:15.518192+00:00
-- url     : https://prove2.me/submissions/5d5c4e95-8209-452c-988d-d7bc23d56c1b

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
namespace Redheffer
theorem _root_.solution (N : ℕ) :
    (∑ i ∈ Finset.range N, (μ (i + 2) : ℤ)) = ∑ k ∈ Finset.Icc 2 (N + 1), (μ k : ℤ) := by
  apply Finset.sum_nbij' (fun i => i + 2) (fun k => k - 2) <;> intros <;> simp_all
  all_goals omega
end Redheffer
