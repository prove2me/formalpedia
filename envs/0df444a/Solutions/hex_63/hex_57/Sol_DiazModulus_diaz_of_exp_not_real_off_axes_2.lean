-- Prove2me | solution 2 for DiazModulus.diaz_of_exp_not_real_off_axes
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:49:35.77638+00:00
-- url     : https://prove2.me/submissions/abc6e828-af5d-4381-929f-a0d354ad3b40
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_38.hex_06.Def_DiazModulus
import Theorems.hex_b1.hex_43.Thm_DiazModulus_diaz_of_schanuel
import Theorems.hex_da.hex_0a.Thm_OAI_NumberTheory_Transcendence_schanuel

open Complex ComplexConjugate in
theorem solution :
    ∀ u : ℂ, u ≠ 0 → IsAlgebraic ℚ ((‖u‖ : ℝ) : ℂ) → (Complex.exp u).im ≠ 0 →
      ¬ (u.im = 0 ∨ u.re = 0) → Transcendental ℚ (Complex.exp u) := by
  intro u hu ha
  intros
  exact (DiazModulus.diaz_of_schanuel (fun n x hx => OAI.NumberTheory.Transcendence.schanuel n x hx)) u hu ha
