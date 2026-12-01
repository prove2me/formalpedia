-- Prove2me | solution 1 for Smith.diagG_mul_zeta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:53.554166+00:00
-- url     : https://prove2.me/submissions/f54c9158-6ef3-4471-beb5-9e10cf06a8eb

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant

set_option autoImplicit true
open Matrix Redheffer
open Smith
namespace Smith
theorem _root_.solution (N : ℕ) (g : ℕ → ℤ) (d j : Fin N) :
    (diagG N g * zeta N) d j = if (d : ℕ) + 1 ∣ (j : ℕ) + 1 then g ((d : ℕ) + 1) else 0 := by
  simp only [Matrix.mul_apply, diagG, Matrix.diagonal_apply, zeta]
  have step : (∑ x : Fin N, (if d = x then g ((d : ℕ) + 1) else 0)
        * (if (x : ℕ) + 1 ∣ (j : ℕ) + 1 then (1 : ℤ) else 0))
      = ∑ x : Fin N, (if x = d then
          (if (x : ℕ) + 1 ∣ (j : ℕ) + 1 then g ((d : ℕ) + 1) else 0) else 0) := by
    apply Finset.sum_congr rfl; intro x _
    by_cases h : x = d
    · simp [h]
    · rw [if_neg h, if_neg (fun hh => h hh.symm), zero_mul]
  rw [step, Finset.sum_ite_eq' Finset.univ d]
  simp
end Smith
