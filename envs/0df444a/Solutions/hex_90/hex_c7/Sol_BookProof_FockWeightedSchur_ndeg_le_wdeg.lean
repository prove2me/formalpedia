-- Prove2me | solution 1 for BookProof.FockWeightedSchur.ndeg_le_wdeg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:56:49.390391+00:00
-- url     : https://prove2.me/submissions/6fcf3d90-b4f3-483b-a39c-19c4e29b372a

import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

open scoped BigOperators

-- The platform's Conf, ndeg and wdeg are unfolded to their exact definitions.
theorem solution {w : ℕ → ℝ} (hw : ∀ k, 1 ≤ w k) (α : ℕ →₀ ℕ) :
    ((α.sum fun _ n => n : ℕ) : ℝ) ≤ α.sum (fun k n => w k ^ 2 * n) := by
  classical
  have hpoint (k : ℕ) : (α k : ℝ) ≤ w k ^ 2 * (α k : ℝ) := by
    have hk : 1 ≤ w k ^ 2 := by
      simpa only [one_mul, pow_two] using
        (mul_le_mul (hw k) (hw k) zero_le_one (le_trans zero_le_one (hw k)))
    calc
      (α k : ℝ) = 1 * (α k : ℝ) := (one_mul _).symm
      _ ≤ w k ^ 2 * (α k : ℝ) :=
        mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
  have hsum (s : Finset ℕ) :
      (∑ k ∈ s, (α k : ℝ)) ≤ ∑ k ∈ s, w k ^ 2 * (α k : ℝ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact add_le_add (hpoint a) ih
  simpa only [Finsupp.sum, Nat.cast_sum] using hsum α.support

#print axioms solution
