-- Prove2me | solution 1 for PvsNP.clause_and_owner_copy_checks_intersect_iff_satisfiable
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:39:06.068362+00:00
-- url     : https://prove2.me/submissions/e2bd23bb-7901-4d7c-a682-2c7cf1c559f9

import Mathlib

set_option autoImplicit false

namespace PvsNP.MixedOrderOccurrenceChecks

/-- Equal values on every pair of copies define one assignment to the
original variables. Variables with no copies can take either default. -/
theorem assignments_factor_iff {Occ Var : Type*} (owner : Occ → Var) (copy : Occ → Bool) :
    (∀ i j, owner i = owner j → copy i = copy j) ↔
      ∃ assignment : Var → Bool, ∀ i, copy i = assignment (owner i) := by
  classical
  constructor
  · intro same
    let assignment : Var → Bool := fun x =>
      if found : ∃ i, owner i = x then copy (Classical.choose found) else false
    refine ⟨assignment, ?_⟩
    intro i
    have found : ∃ j, owner j = owner i := ⟨i, rfl⟩
    simp only [assignment, dif_pos found]
    exact same i (Classical.choose found) (Classical.choose_spec found).symm
  · rintro ⟨assignment, equal⟩ i j h
    simp only [equal, h]

/-- A global satisfying assignment exists iff the clause-local checker and
the owner-consistency checker have a common accepting copy assignment. -/
theorem satisfiable_iff_copy_checkers_intersect {Occ Var Clause : Type*}
    (owner : Occ → Var) (literals : Clause → List (Occ × Bool)) :
    (∃ assignment : Var → Bool,
      ∀ c, ∃ lit ∈ literals c, assignment (owner lit.1) = lit.2) ↔
    (∃ copy : Occ → Bool,
      (∀ c, ∃ lit ∈ literals c, copy lit.1 = lit.2) ∧
      (∀ i j, owner i = owner j → copy i = copy j)) := by
  constructor
  · rintro ⟨assignment, clauses⟩
    exact ⟨assignment ∘ owner, clauses, fun i j equal => congrArg assignment equal⟩
  · rintro ⟨copy, clauses, same⟩
    obtain ⟨assignment, realized⟩ := (assignments_factor_iff owner copy).mp same
    refine ⟨assignment, ?_⟩
    intro c
    obtain ⟨lit, belongs, hit⟩ := clauses c
    exact ⟨lit, belongs, (realized lit.1).symm.trans hit⟩

end PvsNP.MixedOrderOccurrenceChecks

theorem solution {Occ Var Clause : Type} (owner : Occ → Var) (literals : Clause → List (Occ × Bool)) :
    (∃ assignment : Var → Bool,
      ∀ c, ∃ lit ∈ literals c, assignment (owner lit.1) = lit.2) ↔
    (∃ copy : Occ → Bool,
      (∀ c, ∃ lit ∈ literals c, copy lit.1 = lit.2) ∧
      (∀ i j, owner i = owner j → copy i = copy j)) := by
  exact PvsNP.MixedOrderOccurrenceChecks.satisfiable_iff_copy_checkers_intersect owner literals
