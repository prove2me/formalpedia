-- Prove2me | solution 1 for UnambiguousHierCore.single_query_promise_sound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:05:33.660131+00:00
-- url     : https://prove2.me/submissions/1a411556-56e0-4530-beeb-596156395e90

import Definitions.hex_4a.hex_c4.Def_UnambiguousHierCore_9YZVAR

open UnambiguousHierCore

theorem solution {X : Type} (Y N : X → Prop) (O : X → Bool)
    (hY : ∀ x, Y x → O x = true) (hN : ∀ x, N x → O x = false) :
    (∀ x, Y x → ¬ N x) ∧
    (∀ x, (Y x ∨ N x) → (O x = true ↔ Y x)) := by
  have hdisj : ∀ x, Y x → ¬ N x := by
    intro x hy hn
    have h1 := hY x hy
    have h2 := hN x hn
    rw [h1] at h2
    exact Bool.noConfusion h2
  refine ⟨hdisj, ?_⟩
  intro x hdom
  constructor
  · intro ho
    cases hdom with
    | inl hy => exact hy
    | inr hn =>
      have hf := hN x hn
      rw [ho] at hf
      exact Bool.noConfusion hf
  · exact hY x
