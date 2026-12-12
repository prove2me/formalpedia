-- Prove2me | solution 2 for HKOT23.FiniteSampler.product_register_matrix
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:20:01.632875+00:00
-- url     : https://prove2.me/submissions/fe2651ae-0abf-4410-a081-45dc1b711dda

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix

theorem solution {J : Type*} [Fintype J] [DecidableEq J] (X : J → Type*) [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)] :
    ∃ T : (∀ j, Matrix (X j) (X j) ℂ) →*
         Matrix (∀ j, X j) (∀ j, X j) ℂ,
      ∀ A x y, T A x y = ∏ j, A j (x j) (y j) := by
  classical
  let f (A : ∀ j, Matrix (X j) (X j) ℂ) :
      Matrix (∀ j, X j) (∀ j, X j) ℂ :=
    Matrix.of fun x y => ∏ j, A j (x j) (y j)
  have f₁ : f 1 = 1 := by
    ext x y
    change (∏ j, (1 : Matrix (X j) (X j) ℂ) (x j) (y j)) = _
    by_cases H : x=y
    · subst y
      simp [Matrix.one_apply]
    · have h : ∃ j, x j ≠ y j := by
        by_contra hn
        push_neg at hn
        exact H (funext hn)
      obtain ⟨j,hj⟩ := h
      rw [Matrix.one_apply,if_neg H]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [Matrix.one_apply,hj]
  have fMul (A B : ∀ j, Matrix (X j) (X j) ℂ) : f (A*B) = f A*f B := by
    ext x y
    change (∏ j, (A j*B j) (x j) (y j)) = _
    simp only [Matrix.mul_apply,f,Matrix.of_apply]
    rw [Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib]
  exact ⟨{ toFun := f, map_one' := f₁, map_mul' := fMul },fun _ _ _ => rfl⟩
