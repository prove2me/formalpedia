-- Prove2me | solution 1 for PvsNP.proper_scope_tests_cannot_distinguish_sum_fibers
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:19:03.076289+00:00
-- url     : https://prove2.me/submissions/df21b0d0-4f88-4bba-bcba-feb85b362bab

import Mathlib

open scoped BigOperators

namespace PvsNP.ProperScopeReadout

open scoped BigOperators

variable {Index Symbol : Type*} [Fintype Index] [DecidableEq Index]
  [AddCommGroup Symbol]

/-- Every assignment on a proper scope extends to a word with any prescribed sum. -/
theorem extend_to_sum (scope : Finset Index) (missing : scope ≠ Finset.univ)
    (word : Index → Symbol) (target : Symbol) :
    ∃ completion : Index → Symbol,
      (∑ i, completion i) = target ∧ ∀ i ∈ scope, completion i = word i := by
  classical
  have outside : ∃ i, i ∉ scope := by
    by_contra! full
    exact missing (Finset.eq_univ_of_forall full)
  obtain ⟨pivot, hpivot⟩ := outside
  let adjustment := target - ∑ i, word i
  let completion (i : Index) := word i + if i = pivot then adjustment else 0
  refine ⟨completion, ?_, ?_⟩
  · calc
      (∑ i, completion i) = (∑ i, word i) + ∑ i, if i = pivot then adjustment else 0 :=
        Finset.sum_add_distrib
      _ = target := by simp [adjustment]
  · intro i hi
    have different : i ≠ pivot := by
      rintro rfl
      exact hpivot hi
    simp [completion, different]

/-- All predicates on proper scopes that hold on one sum fiber hold on every word. -/
theorem every_word_passes_proper_scope_tests
    (test : (scope : Finset Index) → (scope → Symbol) → Prop)
    (target : Symbol)
    (valid : ∀ word : Index → Symbol, (∑ i, word i) = target →
      ∀ scope, scope ≠ Finset.univ → test scope (fun i => word i.val)) :
    ∀ (word : Index → Symbol) scope, scope ≠ Finset.univ →
      test scope (fun i => word i.val) := by
  intro word scope missing
  obtain ⟨completion, hsum, hagree⟩ := extend_to_sum scope missing word target
  have restricted : (fun i : scope => completion i.val) = (fun i : scope => word i.val) :=
    funext fun i => hagree i.val i.property
  simpa only [restricted] using valid completion hsum scope missing

end PvsNP.ProperScopeReadout

theorem solution {Index Symbol : Type} [Fintype Index] [DecidableEq Index] [AddCommGroup Symbol]
    (test : (scope : Finset Index) → (scope → Symbol) → Prop)
    (target : Symbol)
    (valid : ∀ word : Index → Symbol, (∑ i, word i) = target →
      ∀ scope, scope ≠ Finset.univ → test scope (fun i => word i.val)) :
    ∀ (word : Index → Symbol) scope, scope ≠ Finset.univ →
      test scope (fun i => word i.val) := by
  exact PvsNP.ProperScopeReadout.every_word_passes_proper_scope_tests test target valid
