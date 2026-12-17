-- Prove2me | solution 1 for NewTensor.G_eq_christoffel_antisymm
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-17T02:08:31.545797+00:00
-- url     : https://prove2.me/submissions/d8b3f1cb-3f06-4e2f-9e38-0a71f8b46d23

import Mathlib
import Definitions.hex_04.hex_a9.Def_NewTensor_Defs

open NewTensor

theorem solution (n : ℕ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hg : ∀ x, (g x).IsSymm) (α β γ : Fin n) (x : Fin n → ℝ) :
    G n g α β γ x =
      christoffelFirst n g β α γ x - christoffelFirst n g α β γ x := by
  have heq : (fun y => g y β α) = (fun y => g y α β) := by
    funext y
    exact (hg y).apply α β
  have hp : partialG n g γ β α x = partialG n g γ α β x := by
    unfold partialG
    rw [heq]
  unfold G christoffelFirst
  rw [hp]
  ring
