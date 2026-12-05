-- Prove2me | solution 1 for PvsNP.TypedStackEffects.prefix_replacement_composition
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T01:22:08.76031+00:00
-- url     : https://prove2.me/submissions/57ed4ddc-722d-4a77-b975-205e38959366

import Mathlib.Data.List.Infix

set_option autoImplicit false

namespace PvsNP.TypedStackEffects

variable {α : Type}

/-- Stack words begin at the top. An effect replaces a required prefix
with the symbols it leaves, keeping the underlying tail. -/
structure Effect (α : Type) where
  needs : List α
  leaves : List α

def Effect.Holds (effect : Effect α) (initial final : List α) : Prop :=
  ∃ tail : List α, initial = effect.needs ++ tail ∧ final = effect.leaves ++ tail

def compose [DecidableEq α] (first second : Effect α) : Option (Effect α) :=
  if second.needs <+: first.leaves then
    some ⟨first.needs, second.leaves ++ first.leaves.drop second.needs.length⟩
  else if first.leaves <+: second.needs then
    some ⟨first.needs ++ second.needs.drop first.leaves.length, second.leaves⟩
  else none

private theorem prefix_of_equal_extensions {left right tail rest : List α}
    (equal : left ++ tail = right ++ rest) (short : left.length ≤ right.length) : left <+: right := by
  rw [List.prefix_iff_eq_take]
  have prefixes := congrArg (List.take left.length) equal
  simpa only [List.take_append_of_le_length short, List.take_append_of_le_length (Nat.le_refl _),
    List.take_length] using prefixes

private theorem compose_of_short_need (first second : Effect α) {residual initial final : List α}
    (fits : second.needs ++ residual = first.leaves) :
    (Effect.mk first.needs (second.leaves ++ residual)).Holds initial final ↔
      ∃ middle, first.Holds initial middle ∧ second.Holds middle final := by
  constructor
  · rintro ⟨tail, starts, ends⟩
    refine ⟨first.leaves ++ tail, ⟨tail, starts, rfl⟩, residual ++ tail, ?_, ?_⟩
    · rw [← List.append_assoc, fits]
    · simpa only [List.append_assoc] using ends
  · rintro ⟨middle, ⟨tail, starts, reaches⟩, ⟨rest, takes, ends⟩⟩
    have sameTail : residual ++ tail = rest := by
      have eq : second.needs ++ (residual ++ tail) = second.needs ++ rest := by
        rw [← List.append_assoc, fits, ← reaches, takes]
      exact List.append_cancel_left eq
    exact ⟨tail, starts, by simpa only [← sameTail, List.append_assoc] using ends⟩

private theorem compose_of_short_leave (first second : Effect α) {residual initial final : List α}
    (fits : first.leaves ++ residual = second.needs) :
    (Effect.mk (first.needs ++ residual) second.leaves).Holds initial final ↔
      ∃ middle, first.Holds initial middle ∧ second.Holds middle final := by
  constructor
  · rintro ⟨tail, starts, ends⟩
    refine ⟨second.needs ++ tail, ⟨residual ++ tail, ?_, ?_⟩, tail, rfl, ends⟩
    · simpa only [List.append_assoc] using starts
    · rw [← List.append_assoc, fits]
  · rintro ⟨middle, ⟨tail, starts, reaches⟩, ⟨rest, takes, ends⟩⟩
    have sameTail : tail = residual ++ rest := by
      have eq : first.leaves ++ tail = first.leaves ++ (residual ++ rest) := by
        rw [← List.append_assoc, fits, ← takes, reaches]
      exact List.append_cancel_left eq
    exact ⟨rest, by simpa only [sameTail, List.append_assoc] using starts, ends⟩

/-- The two residual stack words summarize all possible initial stacks,
including the fact that a mismatched internal pop cannot be repaired. -/
theorem compose_correct [DecidableEq α] (first second : Effect α) (initial final : List α) :
    (∃ combined, compose first second = some combined ∧ combined.Holds initial final) ↔
      ∃ middle, first.Holds initial middle ∧ second.Holds middle final := by
  by_cases shortNeed : second.needs <+: first.leaves
  · simpa [compose, shortNeed] using
      (compose_of_short_need first second (initial := initial) (final := final)
        (List.prefix_append_drop shortNeed).symm)
  · by_cases shortLeave : first.leaves <+: second.needs
    · simpa [compose, shortNeed, shortLeave] using
        (compose_of_short_leave first second (initial := initial) (final := final)
          (List.prefix_append_drop shortLeave).symm)
    · simp only [compose, shortNeed, shortLeave, if_false, reduceCtorEq, false_and, exists_false,
        false_iff]
      rintro ⟨_, ⟨tail, _, reaches⟩, ⟨rest, takes, _⟩⟩
      have equal : first.leaves ++ tail = second.needs ++ rest := reaches.symm.trans takes
      rcases Nat.le_total first.leaves.length second.needs.length with le | le
      · exact shortLeave (prefix_of_equal_extensions equal le)
      · exact shortNeed (prefix_of_equal_extensions equal.symm le)

/-- A statement of the exact composition law using only lists. -/
theorem prefix_replacement_composition (u v w z initial final : List α) :
    (∃ intermediate,
      (∃ tail, initial = u ++ tail ∧ intermediate = v ++ tail) ∧
      (∃ tail, intermediate = w ++ tail ∧ final = z ++ tail)) ↔
    ((w <+: v) ∧ ∃ tail, initial = u ++ tail ∧ final = (z ++ v.drop w.length) ++ tail) ∨
    ((v <+: w) ∧ ∃ tail, initial = (u ++ w.drop v.length) ++ tail ∧ final = z ++ tail) := by
  constructor
  · rintro ⟨intermediate, ⟨tail, begins, first⟩, ⟨rest, second, finishes⟩⟩
    have equal := first.symm.trans second
    have path : ∃ middle, (Effect.mk u v).Holds initial middle ∧
        (Effect.mk w z).Holds middle final :=
      ⟨intermediate, ⟨tail, begins, first⟩, ⟨rest, second, finishes⟩⟩
    rcases Nat.le_total w.length v.length with leftShort | rightShort
    · have fits := prefix_of_equal_extensions equal.symm leftShort
      exact Or.inl ⟨fits, (compose_of_short_need ⟨u, v⟩ ⟨w, z⟩
        (List.prefix_append_drop fits).symm).mpr path⟩
    · have fits := prefix_of_equal_extensions equal rightShort
      exact Or.inr ⟨fits, (compose_of_short_leave ⟨u, v⟩ ⟨w, z⟩
        (List.prefix_append_drop fits).symm).mpr path⟩
  · rintro (⟨fits, collapsed⟩ | ⟨fits, collapsed⟩)
    · exact (compose_of_short_need ⟨u, v⟩ ⟨w, z⟩
        (List.prefix_append_drop fits).symm).mp collapsed
    · exact (compose_of_short_leave ⟨u, v⟩ ⟨w, z⟩
        (List.prefix_append_drop fits).symm).mp collapsed

end PvsNP.TypedStackEffects

theorem solution {α : Type} (u v w z initial final : List α) :
    (∃ intermediate,
      (∃ tail, initial = u ++ tail ∧ intermediate = v ++ tail) ∧
      (∃ tail, intermediate = w ++ tail ∧ final = z ++ tail)) ↔
    ((w <+: v) ∧ ∃ tail, initial = u ++ tail ∧ final = (z ++ v.drop w.length) ++ tail) ∨
    ((v <+: w) ∧ ∃ tail, initial = (u ++ w.drop v.length) ++ tail ∧ final = z ++ tail) :=
  PvsNP.TypedStackEffects.prefix_replacement_composition u v w z initial final
