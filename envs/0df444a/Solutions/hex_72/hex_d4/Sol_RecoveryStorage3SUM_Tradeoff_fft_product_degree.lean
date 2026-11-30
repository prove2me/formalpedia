-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.fft_product_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:08:39.73729+00:00
-- url     : https://prove2.me/submissions/e9698693-44fc-4437-9c2a-9fd2b7cc992f

import Mathlib
set_option autoImplicit false
open Polynomial
theorem solution (p : ℕ) (hp : 0 < p) (S T : ℕ → ℤ) (k : ℕ) (hk : 2 * p ≤ k + 1) :
    ((∑ u ∈ Finset.range p, C (S u) * X ^ u) * (∑ v ∈ Finset.range p, C (T v) * X ^ v)).coeff k
      = 0 := by
  have hdeg : ∀ (W : ℕ → ℤ), (∑ u ∈ Finset.range p, C (W u) * X ^ u).natDegree ≤ p - 1 := by
    intro W
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro u hu
    have := Finset.mem_range.mp hu
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  calc _ ≤ _ := Polynomial.natDegree_mul_le
    _ ≤ (p - 1) + (p - 1) := add_le_add (hdeg S) (hdeg T)
    _ < k := by omega
