-- Prove2me | solution 1 for GlobalTheory.StringDecomp.flatMap_single
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:08:53.348788+00:00
-- url     : https://prove2.me/submissions/52bef88c-5253-4290-bf11-6627ad3ee452

import Mathlib.Data.List.Basic

theorem solution {γ : Type*} (f : ℕ → γ) : ∀ l : List ℕ, List.flatMap (fun a => [f a]) l = l.map f := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]
