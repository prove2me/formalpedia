-- Prove2me | solution 1 for PvsNP.false_additive_sweep_fingerprint_bound
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T02:45:42.436582+00:00
-- url     : https://prove2.me/submissions/7955929b-ddec-44fd-81fb-1126a449776c

import Mathlib

set_option autoImplicit false

namespace PvsNP.AdditiveSweepPolynomials

open Polynomial

variable {R : Type*} [CommSemiring R]

/-- The letter at index i is the coefficient of X^i. -/
noncomputable def packedWord : List R → R[X]
  | [] => 0
  | a :: tail => C a + X * packedWord tail

theorem coefficient_of_word (w : List R) (i : ℕ) :
    (packedWord w).coeff i = (w[i]?).getD 0 := by
  induction w generalizing i with
  | nil => simp [packedWord]
  | cons a tail ih =>
      cases i with
      | zero => simp [packedWord]
      | succ i => simpa [packedWord, coeff_X_mul] using ih i

theorem concat_polynomial (u v : List R) :
    packedWord (u ++ v) = packedWord u + X ^ u.length * packedWord v := by
  induction u with
  | nil => simp [packedWord]
  | cons a u ih =>
      simp only [List.cons_append, packedWord, ih, mul_add, List.length_cons, pow_succ]
      rw [show X * (X ^ u.length * packedWord v) = (X ^ u.length * X) * packedWord v by
        ac_rfl]
      ac_rfl

/-- No input words need to share a grammar. Linearity checks the total
pointwise addition by one polynomial identity. -/
theorem sum_polynomial_zero_iff {I : Type*} (streams : Finset I) (w : I → List R) :
    (∑ i ∈ streams, packedWord (w i)) = 0 ↔
      ∀ t : ℕ, (∑ i ∈ streams, ((w i)[t]?).getD 0) = 0 := by
  simp only [Polynomial.ext_iff, finsetSum_coeff, coefficient_of_word, coeff_zero]

theorem aligned_sum_zero_iff {I : Type*} (streams : Finset I) (w : I → List R)
    (length : ℕ) (aligned : ∀ i ∈ streams, (w i).length = length) :
    (∑ i ∈ streams, packedWord (w i)) = 0 ↔
      ∀ t < length, (∑ i ∈ streams, ((w i)[t]?).getD 0) = 0 := by
  rw [sum_polynomial_zero_iff]
  constructor
  · exact fun h t _ => h t
  · intro h t
    by_cases valid : t < length
    · exact h t valid
    · apply Finset.sum_eq_zero
      intro i present
      have outside : (w i).length ≤ t := by rw [aligned i present]; omega
      simp [List.getElem?_eq_none outside]

/-- Evaluation of a concatenation uses one binary exponent and reuses the
two evaluations already computed for its children. -/
theorem eval_concat_polynomial (a : R) (u v : List R) :
    (packedWord (u ++ v)).eval a =
      (packedWord u).eval a + a ^ u.length * (packedWord v).eval a := by
  simp [concat_polynomial]

theorem packedWord_fold (w : List R) :
    packedWord w = w.foldr (fun a p => C a + X * p) 0 := by
  induction w with
  | nil => rfl
  | cons a rest ih => simp only [packedWord, List.foldr_cons, ih]

/-- A false aligned identity can pass at fewer field elements than the
common word length. This is the univariate one-sided fingerprint bound. -/
theorem false_test_accepts_fewer_than_length {F I : Type*} [Field F] [DecidableEq F]
    (streams : Finset I) (w : I → List F) (length : ℕ)
    (aligned : ∀ i ∈ streams, (w i).length = length) (seeds : Finset F)
    (invalid : ∃ t < length, (∑ i ∈ streams, ((w i)[t]?).getD 0) ≠ 0) :
    (seeds.filter fun seed => (∑ i ∈ streams, packedWord (w i)).eval seed = 0).card <
      length := by
  let p := ∑ i ∈ streams, packedWord (w i)
  have nonzero : p ≠ 0 := by
    intro zero
    obtain ⟨t, ht, h⟩ := invalid
    exact h ((aligned_sum_zero_iff streams w length aligned).mp zero t ht)
  have degreeBound : p.natDegree < length := by
    apply (natDegree_lt_iff_degree_lt nonzero).mpr
    apply (degree_lt_iff_coeff_zero p length).mpr
    intro t out
    simp only [p, finsetSum_coeff, coefficient_of_word]
    apply Finset.sum_eq_zero
    intro i hi
    have tooFar : (w i).length ≤ t := (aligned i hi).trans_le out
    simp [List.getElem?_eq_none tooFar]
  refine (card_le_degree_of_subset_roots (p := p) ?_).trans_lt degreeBound
  intro seed member
  have accepted := (Finset.mem_filter.mp (Finset.mem_def.mpr member)).2
  exact (mem_roots nonzero).mpr accepted

end PvsNP.AdditiveSweepPolynomials

open scoped BigOperators

theorem solution {F I : Type} [Field F] [DecidableEq F] (streams : Finset I) (w : I → List F)
    (length : ℕ) (aligned : ∀ i ∈ streams, (w i).length = length) (seeds : Finset F)
    (invalid : ∃ t < length, (∑ i ∈ streams, ((w i)[t]?).getD 0) ≠ 0) :
    let code := fun u : List F =>
      u.foldr (fun a p => Polynomial.C a + Polynomial.X * p) (0 : Polynomial F)
    (seeds.filter fun seed => (∑ i ∈ streams, code (w i)).eval seed = 0).card < length := by
  simpa only [PvsNP.AdditiveSweepPolynomials.packedWord_fold] using
    PvsNP.AdditiveSweepPolynomials.false_test_accepts_fewer_than_length streams w length aligned seeds invalid
