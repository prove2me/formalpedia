-- Prove2me | solution 1 for Sublemma.MO.mo_362173
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:32:40.558653+00:00
-- url     : https://prove2.me/submissions/1619c471-9fd5-4c73-94e3-fc74d532e6ff

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

theorem solution : ∀ (p : ℕ) (a b c x y z : ZMod p),
    let U (a b c : ZMod p) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
      !![1, a, c; 0, 1, b; 0, 0, 1]
    U a b c * U x y z = U x y z * U a b c ↔ a*y=x*b := by
  intro p a b c x y z U
  simp only [U]
  constructor
  · intro h
    have := congrFun (congrFun h 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linear_combination this
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> first | linear_combination h | ring
