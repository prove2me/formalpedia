-- Prove2me | solution 1 for PvsNP.MirroredPolynomialAlarm.exact_or_requires_full_support
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T10:47:13.690413+00:00
-- url     : https://prove2.me/submissions/7125fd31-9d49-455d-b293-bf4349f8df17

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


set_option autoImplicit false

namespace PvsNP.MirroredPolynomialAlarm

/-- There is one telescoping term for each occurrence, even when two local
stencil arguments denote the same site on a small cyclic window. -/
def telescope {I R : Type} [Monoid R] (first second : I → R) : List I → List (I × R)
  | [] => []
  | i :: rest =>
    (i, (rest.map second).prod) ::
      (telescope first second rest).map (fun item => (item.1, first i * item.2))

theorem product_difference {I R : Type} [CommRing R] (first second : I → R)
    (inputs : List I) :
    (inputs.map first).prod - (inputs.map second).prod =
      ((telescope first second inputs).map (fun item =>
        item.2 * (first item.1 - second item.1))).sum := by
  induction inputs with
  | nil => simp [telescope]
  | cons i rest ih =>
    simp only [List.map_cons, List.prod_cons, telescope, List.sum_cons]
    have tail :
        (((telescope first second rest).map (fun item => (item.1, first i * item.2))).map
          (fun item => item.2 * (first item.1 - second item.1))).sum =
        first i * ((telescope first second rest).map (fun item =>
          item.2 * (first item.1 - second item.1))).sum := by
      rw [List.map_map]
      change ((telescope first second rest).map (fun item =>
        (first i * item.2) * (first item.1 - second item.1))).sum = _
      simp only [mul_assoc, List.sum_map_mul_left]
    rw [tail, ← ih]
    ring

/-- Over the Boolean field the OR of previous alarm bits and a worker
mismatch is a bounded-degree combination of those three generators. -/
theorem alarm_ideal (old neighbor first second : ZMod 2) :
    1 + (1+old)*(1+neighbor)*(1+(first+second)) =
      old + (1+old)*neighbor + (1+old)*(1+neighbor)*(first+second) := by
  fin_cases old <;> fin_cases neighbor <;> fin_cases first <;> fin_cases second <;> decide

def backwardOr (row : ℤ → Bool) (x : ℤ) : Bool := row x || row (x-1)

/-- After t steps of OR propagation there are t+1 distinct initial inputs
that can independently set the terminal cell. -/
theorem backwardOr_readout (seed : ℤ → Bool) (t : ℕ) (x : ℤ) :
    ((backwardOr^[t]) seed) x = true ↔
      ∃ lag : ℕ, lag ≤ t ∧ seed (x-lag) = true := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', backwardOr, Bool.or_eq_true, ih, ih]
    constructor
    · rintro (⟨lag, bound, reads⟩ | ⟨lag, bound, reads⟩)
      · exact ⟨lag, by omega, reads⟩
      · refine ⟨lag+1, by omega, ?_⟩
        have coordinates : x - ((lag+1 : ℕ) : ℤ) = x-1-(lag : ℤ) := by push_cast; omega
        rwa [coordinates]
    · rintro ⟨lag, bound, reads⟩
      cases lag with
      | zero => exact Or.inl ⟨0, by omega, reads⟩
      | succ lag =>
        refine Or.inr ⟨lag, by omega, ?_⟩
        have coordinates : x-1-(lag : ℤ) = x - ((lag+1 : ℕ) : ℤ) := by push_cast; omega
        rwa [coordinates]

open PvsNP.BooleanSquarefreeWitness (evaluate coefficients_unique)

private def anyCoefficient {I : Type} [DecidableEq I] (observed support : Finset I) : ZMod 2 :=
  if support.Nonempty ∧ support ⊆ observed then 1 else 0

private theorem anyCoefficient_eval {I : Type} [DecidableEq I]
    (observed active : Finset I) :
    evaluate (anyCoefficient observed) active = if (active ∩ observed).Nonempty then 1 else 0 := by
  classical
  unfold evaluate anyCoefficient
  rw [← Finset.sum_filter]
  have supported : active.powerset.filter (fun s => s.Nonempty ∧ s ⊆ observed) =
      (active ∩ observed).powerset.erase ∅ := by
    ext support
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase,
      Finset.subset_inter_iff, Finset.nonempty_iff_ne_empty]
    tauto
  rw [supported, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases seen : (active ∩ observed).Nonempty
  · have emptyMember : (∅ : Finset I) ∈ (active ∩ observed).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [if_pos seen, Finset.card_erase_of_mem emptyMember, Finset.card_powerset]
    have atLeast : 1 ≤ (2 : ℕ)^(active ∩ observed).card := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub atLeast]
    have two : (2 : ZMod 2) = 0 := by decide
    have positive := seen.card_pos
    simp [two, positive.ne']
  · have empty : active ∩ observed = ∅ := Finset.not_nonempty_iff_eq_empty.mp seen
    simp [empty]

/-- Any exact Boolean polynomial for OR on a set of variables has a
nonzero coefficient at the monomial using the whole set. -/
theorem exact_or_full_degree {I : Type} [Fintype I] [DecidableEq I]
    (coefficient : Finset I → ZMod 2) (observed : Finset I) (nonempty : observed.Nonempty)
    (exactOnCube : ∀ active,
      evaluate coefficient active = if (active ∩ observed).Nonempty then 1 else 0) :
    coefficient observed = 1 := by
  classical
  have same := coefficients_unique coefficient (anyCoefficient observed) (fun active =>
    (exactOnCube active).trans (anyCoefficient_eval observed active).symm)
  rw [same]
  simp [anyCoefficient, nonempty]

#print axioms product_difference
#print axioms exact_or_full_degree

end PvsNP.MirroredPolynomialAlarm

theorem solution {I : Type} [Fintype I] [DecidableEq I] (coefficient : Finset I → ZMod 2)
    (observed : Finset I) (nonempty : observed.Nonempty)
    (exactOnCube : ∀ active : Finset I,
      (∑ support ∈ active.powerset, coefficient support) =
        if (active ∩ observed).Nonempty then 1 else 0) :
    coefficient observed = 1 := by
  exact PvsNP.MirroredPolynomialAlarm.exact_or_full_degree coefficient observed nonempty exactOnCube
