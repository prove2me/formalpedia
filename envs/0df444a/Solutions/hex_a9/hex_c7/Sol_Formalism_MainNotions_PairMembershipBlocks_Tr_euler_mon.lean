-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.euler_mon
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:15:23.673527+00:00
-- url     : https://prove2.me/submissions/20b740a7-f8e3-41bb-b205-29e089fad1e3

import Mathlib
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
variable {σ R : Type*} [CommSemiring R]
theorem solution (i : σ) (s : σ →₀ ℕ) (q : R) : X i * pderiv i (monomial s q) = monomial s (s i • q) := by
  rw [pderiv_monomial, X, monomial_mul]
  by_cases h : s i = 0
  · simp [h]
  · have : Finsupp.single i 1 + (s - Finsupp.single i 1) = s := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hj]
    rw [this, one_mul, nsmul_eq_mul, mul_comm]
