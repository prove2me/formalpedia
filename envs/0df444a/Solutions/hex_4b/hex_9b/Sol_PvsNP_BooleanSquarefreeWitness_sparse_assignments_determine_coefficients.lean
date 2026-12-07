-- Prove2me | solution 1 for PvsNP.BooleanSquarefreeWitness.sparse_assignments_determine_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T10:47:13.835677+00:00
-- url     : https://prove2.me/submissions/fece2831-70db-40b9-a49a-98cbd2130ad3

import Mathlib

set_option autoImplicit false

namespace PvsNP.BooleanSquarefreeWitness

variable {I R : Type} [Fintype I] [DecidableEq I]

/-- A set of active indices is the assignment that is one exactly on those
indices. Evaluating a squarefree polynomial sums its subset coefficients. -/
def evaluate [AddCommMonoid R] (coefficient : Finset I → R) (active : Finset I) : R :=
  ∑ support ∈ active.powerset, coefficient support

theorem evaluate_dense [AddCommMonoid R] (coefficient : Finset I → R) (active : Finset I) :
    evaluate coefficient active = ∑ support : Finset I,
      if support ⊆ active then coefficient support else 0 := by
  unfold evaluate
  rw [← Finset.sum_filter]
  congr 1
  ext support
  simp

omit [Fintype I] in
/-- Agreement on a downward-closed set of tests determines the coefficients
of all monomials in that same set. -/
theorem coefficients_agree_on_downset [AddCommGroup R] (first second : Finset I → R)
    (tests : Finset I → Prop)
    (downward : ∀ small large, small ⊆ large → tests large → tests small)
    (same : ∀ active, tests active → evaluate first active = evaluate second active) :
    ∀ active, tests active → first active = second active := by
  intro active
  refine Finset.strongInductionOn active ?_
  intro active ih tested
  have equality := same active tested
  unfold evaluate at equality
  have sumSmaller :
      ∑ support ∈ active.powerset.erase active, first support =
      ∑ support ∈ active.powerset.erase active, second support := by
    apply Finset.sum_congr rfl
    intro support member
    have subset := Finset.mem_powerset.mp (Finset.mem_of_mem_erase member)
    exact ih support (Finset.ssubset_iff_subset_ne.mpr ⟨subset, Finset.ne_of_mem_erase member⟩)
      (downward support active subset tested)
  rw [← Finset.sum_erase_add _ first (Finset.mem_powerset_self active),
    ← Finset.sum_erase_add _ second (Finset.mem_powerset_self active), sumSmaller] at equality
  exact add_left_cancel equality

omit [Fintype I] in
theorem coefficients_unique [AddCommGroup R] (first second : Finset I → R)
    (same : ∀ active, evaluate first active = evaluate second active) : first = second := by
  funext active
  exact coefficients_agree_on_downset first second (fun _ => True) (fun _ _ _ _ => trivial)
    (fun active _ => same active) active trivial

omit [Fintype I] in
/-- For degree-bounded squarefree polynomials, assignments with at most the
degree bound many ones suffice to check an identity. -/
theorem coefficients_unique_of_sparse_tests [AddCommGroup R] (first second : Finset I → R)
    (degree : ℕ) (firstSmall : ∀ support, degree < support.card → first support = 0)
    (secondSmall : ∀ support, degree < support.card → second support = 0)
    (same : ∀ active, active.card ≤ degree → evaluate first active = evaluate second active) :
    first = second := by
  funext active
  by_cases small : active.card ≤ degree
  · exact coefficients_agree_on_downset first second (fun support => support.card ≤ degree)
      (fun _ _ h large => (Finset.card_le_card h).trans large) same active small
  · exact (firstSmall active (by omega)).trans (secondSmall active (by omega)).symm

def product [Semiring R] (first second : Finset I → R) (support : Finset I) : R :=
  ∑ a : Finset I, ∑ b : Finset I, if a ∪ b = support then first a * second b else 0

/-- Multiplication in the Boolean quotient merges repeated addresses by
set union. It preserves evaluation at every Boolean assignment. -/
theorem evaluate_product [Semiring R] (first second : Finset I → R) (active : Finset I) :
    evaluate (product first second) active = evaluate first active * evaluate second active := by
  simp only [evaluate_dense, product]
  calc
    _ = ∑ support : Finset I, ∑ a : Finset I, ∑ b : Finset I,
        if support ⊆ active ∧ a ∪ b = support then first a * second b else 0 := by
      apply Finset.sum_congr rfl
      intro support _
      by_cases inside : support ⊆ active <;> simp [inside]
    _ = ∑ a : Finset I, ∑ b : Finset I, ∑ support : Finset I,
        if support ⊆ active ∧ a ∪ b = support then first a * second b else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_eq_single (a ∪ b)]
      · by_cases left : a ⊆ active <;> by_cases right : b ⊆ active <;>
          simp [Finset.union_subset_iff, left, right]
      · intro support _ other
        simp [Ne.symm other]
      · simp

#print axioms coefficients_unique
#print axioms coefficients_unique_of_sparse_tests
#print axioms evaluate_product

end PvsNP.BooleanSquarefreeWitness

theorem solution {I R : Type} [DecidableEq I] [AddCommGroup R]
    (first second : Finset I → R) (degree : ℕ)
    (firstSmall : ∀ support, degree < support.card → first support = 0)
    (secondSmall : ∀ support, degree < support.card → second support = 0)
    (same : ∀ active : Finset I, active.card ≤ degree →
      (∑ support ∈ active.powerset, first support) =
        ∑ support ∈ active.powerset, second support) :
    first = second := by
  exact PvsNP.BooleanSquarefreeWitness.coefficients_unique_of_sparse_tests
    first second degree firstSmall secondSmall same
