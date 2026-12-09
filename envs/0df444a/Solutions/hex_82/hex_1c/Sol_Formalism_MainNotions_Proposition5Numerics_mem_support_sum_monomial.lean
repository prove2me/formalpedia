-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.mem_support_sum_monomial
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:25:19.449254+00:00
-- url     : https://prove2.me/submissions/426feeaf-4b0b-4847-bb14-09e59adf8b3d

import Mathlib
set_option autoImplicit false

theorem solution {A σ α : Type*} [CommRing A] (s : Finset α) (g : α → σ →₀ ℕ) (c : α → A) (m : σ →₀ ℕ)
    (hm : m ∈ (∑ x ∈ s, MvPolynomial.monomial (g x) (c x)).support) : ∃ x ∈ s, g x = m := by
  classical
  by_contra h
  push_neg at h
  apply MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro x hx
  rw [MvPolynomial.coeff_monomial, if_neg (h x hx)]
