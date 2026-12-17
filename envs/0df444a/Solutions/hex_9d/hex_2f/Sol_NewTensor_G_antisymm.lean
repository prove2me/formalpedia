-- Prove2me | solution 1 for NewTensor.G_antisymm
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:27:51.274053+00:00
-- url     : https://prove2.me/submissions/054160fd-4ad2-4bf2-aac5-7d5a803c26da

import Mathlib
import Definitions.hex_04.hex_a9.Def_NewTensor_Defs

open NewTensor

theorem solution (n : ℕ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (α β γ : Fin n) (x : Fin n → ℝ) :
    G n g α β γ x = -G n g β α γ x := by
  unfold G
  ring
