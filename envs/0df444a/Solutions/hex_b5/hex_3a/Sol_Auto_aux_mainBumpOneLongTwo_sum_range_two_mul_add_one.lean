-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongTwo_sum_range_two_mul_add_one
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:35:43.20577+00:00
-- url     : https://prove2.me/submissions/b7339921-fac3-4639-b3f4-09fcfda67ba1

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{M : Type*} [AddCommMonoid M] (q : ℕ → M) (K : ℕ) :
    (∑ j ∈ Finset.range (2 * K + 1), q j) =
      (∑ j ∈ Finset.range (K + 1), q (2 * j)) +
        ∑ j ∈ Finset.range K, q (2 * j + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun j => q (2 * j)) (K + 1), Finset.sum_range_succ (fun j => q (2 * j + 1)) K,
      show 2 * K + 1 + 1 = 2 * (K + 1) by ring]
    abel
