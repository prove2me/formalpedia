-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_3_3_pairing_symmetries
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:45:03.958161+00:00
-- url     : https://prove2.me/submissions/a8014234-1bb0-47e7-b32e-b032ff8b92f3

import Mathlib

theorem solution {d : ℕ} (g : (Fin d → Bool) → (Fin d → Bool) → ℂ) :
    let gπ : ((Fin d → Bool) → (Fin d → Bool) → ℂ) → (Fin d → Bool) → ℂ :=
      fun h z => h z (fun j => !z j)
    (∀ (k : Fin d) (z : Fin d → Bool),
      gπ (fun a b => g (Function.update a k (b k)) (Function.update b k (a k))) z =
        gπ g (Function.update z k (!z k))) ∧
    (∀ (τ : Equiv.Perm (Fin d)) (z : Fin d → Bool),
      gπ (fun a b => g (a ∘ τ) (b ∘ τ)) z = gπ g (z ∘ τ)) := by
  intro gπ
  refine ⟨?_, ?_⟩
  · intro k z
    simp only [gπ]
    have h1 : Function.update z k ((fun j => !z j) k) = Function.update z k (!z k) := rfl
    have h2 : Function.update (fun j => !z j) k (z k) = (fun j => !(Function.update z k (!z k)) j) := by
      funext j
      by_cases hj : j = k
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    rw [h1, h2]
  · intro τ z
    rfl
