-- Prove2me | solution 1 for TrifferentV2.mem_sliceTails_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:31:35.871012+00:00
-- url     : https://prove2.me/submissions/3736b242-52b0-49f2-8f3d-f597d686db05

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution (a : Sym) (C : List Word) (w : Word) :
    w ∈ sliceTails a C ↔ (a :: w) ∈ C := by
  induction C with
  | nil => simp [sliceTails]
  | cons u us ih =>
    simp only [sliceTails, List.filterMap_cons]
    cases u with
    | nil =>
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact ih
    | cons c ws =>
      by_cases hca : c = a
      · subst hca
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, List.cons.injEq, true_and]
        constructor
        · rintro (rfl | h)
          · left; rfl
          · right; exact ih.mp h
        · rintro (rfl | h)
          · left; rfl
          · right; exact ih.mpr h
      · have hbeq : (c == a) = false := beq_false_of_ne hca
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.cons.injEq]
        constructor
        · intro h; right; exact ih.mp h
        · rintro (⟨h1, _⟩ | h)
          · exact absurd h1.symm hca
          · exact ih.mpr h
