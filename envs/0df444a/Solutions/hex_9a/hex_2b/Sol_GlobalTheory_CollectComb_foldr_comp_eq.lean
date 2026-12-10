-- Prove2me | solution 1 for GlobalTheory.CollectComb.foldr_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:45:39.100578+00:00
-- url     : https://prove2.me/submissions/8148ae75-fc80-4698-9c9a-2e9478b2cb97

import Mathlib

theorem solution {ι X : Type} (c o : ι → X → X) (hc : ∀ a b, a ≠ b → ∀ x, c a (o b x) = o b (c a x)) :
    ∀ (l : List ι), l.Nodup → ∀ F : X,
      l.foldr (fun i g => c i (o i g)) F = l.foldr (fun i g => c i g) (l.foldr (fun i g => o i g) F) := by
  intro l
  induction l with
  | nil => intro _ F; rfl
  | cons a l ih =>
    intro h F
    rw [List.nodup_cons] at h
    have key : ∀ (l' : List ι), a ∉ l' → ∀ y, o a (l'.foldr (fun i g => c i g) y) = l'.foldr (fun i g => c i g) (o a y) := by
      intro l' hl' y
      induction l' with
      | nil => rfl
      | cons b l'' ih2 =>
        simp only [List.mem_cons, not_or] at hl'
        simp only [List.foldr_cons]
        rw [← hc b a (fun h => hl'.1 h.symm), ih2 hl'.2]
    simp only [List.foldr_cons]
    rw [ih h.2 F, key l h.1]
