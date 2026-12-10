-- Prove2me | solution 1 for HKOT23.FiniteSampler.product_register_matrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:05:06.708497+00:00
-- url     : https://prove2.me/submissions/cbf03dd7-2c8e-4469-b2c7-df8adae16d1a

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix
theorem solution {J : Type*} [Fintype J] [DecidableEq J] (X : J → Type*) [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)] :
    ∃ T : (∀ j, Matrix (X j) (X j) ℂ) →*
         Matrix (∀ j, X j) (∀ j, X j) ℂ,
      ∀ A x y, T A x y = ∏ j, A j (x j) (y j) := by
  refine ⟨{ toFun := fun A x y => ∏ j, A j (x j) (y j)
            map_one' := ?_
            map_mul' := ?_ }, fun A x y => rfl⟩
  · ext x y
    simp only [Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.one_apply, hj])
  · intro A B
    refine Matrix.ext fun x y => ?_
    have h : ∀ (M N : Matrix (∀ j, X j) (∀ j, X j) ℂ), (M * N) x y = ∑ z, M x z * N z y := fun M N => rfl
    have h2 : ∀ j, (A * B) j (x j) (y j) = ∑ z, A j (x j) z * B j z (y j) := fun j => rfl
    show ∏ j, (A * B) j (x j) (y j) = ((Matrix.of fun (x y : ∀ j, X j) => ∏ j, A j (x j) (y j)) * (Matrix.of fun (x y : ∀ j, X j) => ∏ j, B j (x j) (y j))) x y
    rw [h]
    simp only [h2, Matrix.of_apply]
    rw [Finset.prod_univ_sum]
    simp [Finset.prod_mul_distrib]
