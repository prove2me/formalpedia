-- Prove2me | solution 1 for ProperEqExtensive.Sec4.lemma_4_3_four_argmax
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:54:30.127877+00:00
-- url     : https://prove2.me/submissions/0f8a146c-30e4-46ad-8c64-ebab5970457d

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_3_four_argmax' {α : Type} (A B : Set α) (hAB : A ⊆ B) (lam : α → ℝ)
    (hinj : Set.InjOn lam B) (m m' : α) (hmA : m ∈ A) (hmB : ∀ s ∈ B, lam s ≤ lam m)
    (hm'A : m' ∈ A) (hm' : ∀ s ∈ A, lam s ≤ lam m') : m' = m := by
  have h1 : lam m' ≤ lam m := hmB m' (hAB hm'A)
  have h2 : lam m ≤ lam m' := hm' m hmA
  exact hinj (hAB hm'A) (hAB hmA) (le_antisymm h1 h2)

end ProperEqExtensive.Sec4

theorem solution {α : Type} (A B : Set α) (hAB : A ⊆ B) (lam : α → ℝ)
    (hinj : Set.InjOn lam B) (m m' : α) (hmA : m ∈ A) (hmB : ∀ s ∈ B, lam s ≤ lam m)
    (hm'A : m' ∈ A) (hm' : ∀ s ∈ A, lam s ≤ lam m') : m' = m :=
  ProperEqExtensive.Sec4.lemma_4_3_four_argmax' A B hAB lam hinj m m' hmA hmB hm'A hm'
