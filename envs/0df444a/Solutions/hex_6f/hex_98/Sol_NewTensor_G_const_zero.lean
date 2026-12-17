-- Prove2me | solution 1 for NewTensor.G_const_zero
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:27:52.180244+00:00
-- url     : https://prove2.me/submissions/cc4fbf74-c22b-45b4-aaa5-7f3b9f4f23eb

import Mathlib
import Definitions.hex_04.hex_a9.Def_NewTensor_Defs

open NewTensor

theorem solution (n : ℕ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hconst : ∀ y, g y = g 0) (α β γ : Fin n) (x : Fin n → ℝ) :
    G n g α β γ x = 0 := by
  have h : ∀ β γ : Fin n, (fun y => g y β γ) = fun _ => g 0 β γ := by
    intro β γ
    funext y
    rw [hconst y]
  unfold G partialG
  rw [h β γ, h α γ]
  simp
