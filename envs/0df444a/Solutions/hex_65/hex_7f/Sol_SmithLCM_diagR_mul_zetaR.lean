-- Prove2me | solution 1 for SmithLCM.diagR_mul_zetaR
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:18.495246+00:00
-- url     : https://prove2.me/submissions/a3f2973c-044a-4718-a2e1-9888e189a44a

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM

set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]
namespace SmithLCM
theorem _root_.solution (N : ℕ) (g : ℕ → R) (d j : Fin N) :
    (diagR N g * zetaR (R := R) N) d j
      = if (d : ℕ) + 1 ∣ (j : ℕ) + 1 then g ((d : ℕ) + 1) else 0 := by
  simp only [Matrix.mul_apply, diagR, Matrix.diagonal_apply, zetaR]
  have step : (∑ x : Fin N, (if d = x then g ((d : ℕ) + 1) else 0)
        * (if (x : ℕ) + 1 ∣ (j : ℕ) + 1 then (1 : R) else 0))
      = ∑ x : Fin N, (if x = d then
          (if (x : ℕ) + 1 ∣ (j : ℕ) + 1 then g ((d : ℕ) + 1) else 0) else 0) := by
    apply Finset.sum_congr rfl; intro x _
    by_cases h : x = d
    · simp [h]
    · rw [if_neg h, if_neg (fun hh => h hh.symm), zero_mul]
  rw [step, Finset.sum_ite_eq' Finset.univ d]
  simp
end SmithLCM
