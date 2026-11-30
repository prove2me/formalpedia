-- Prove2me | solution 1 for SubspaceTheorem.subspace_of_linear_constraint
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-11-27T11:00:04.178926+00:00
-- url     : https://prove2.me/submissions/1a9b1f62-5306-4f74-a272-d7cbc4599549

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option autoImplicit false

-- Target: SubspaceTheorem.subspace_of_linear_constraint (80e2daea-1e65-4d20-b89b-a3f991a45ada)
theorem solution
    (n : ℕ) (hn : 1 ≤ n)
    (a : Fin n → ℚ) (ha : a ≠ 0) :
    let f : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun x => ∑ j, a j * x j
        map_add' := fun x y => by simp [Finset.sum_add_distrib, mul_add]
        map_smul' := fun c x => by simp [Finset.mul_sum]; congr 1; ext j; ring }
    LinearMap.ker f ≠ ⊤ := by
  have _ := hn
  rw [ne_eq, LinearMap.ker_eq_top]
  intro hf
  apply ha
  funext i
  let e : Fin n → ℚ := fun j => if j = i then 1 else 0
  have h1 : (∑ j : Fin n, a j * e j) = a i := by
    simp [e, mul_ite, Finset.sum_ite_eq']
  have h2 : (∑ j : Fin n, a j * e j) = 0 := by
    have heq := (LinearMap.ext_iff.mp hf) e
    simpa using heq
  exact h1.symm.trans h2
