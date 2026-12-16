-- Prove2me | solution 4 for DiazModulus.diaz_of_exp_not_real_irrational_angle_period_aligned
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:49:27.918115+00:00
-- url     : https://prove2.me/submissions/b4f775a1-9854-413f-8fd4-b551fe2b90df
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_38.hex_06.Def_DiazModulus
import Theorems.hex_b1.hex_43.Thm_DiazModulus_diaz_of_schanuel
import Theorems.hex_da.hex_0a.Thm_OAI_NumberTheory_Transcendence_schanuel

open Complex ComplexConjugate in
theorem solution :
    ∀ u : ℂ, u ≠ 0 → IsAlgebraic ℚ ((‖u‖ : ℝ) : ℂ) → (Complex.exp u).im ≠ 0 →
      ¬ (u.im = 0 ∨ u.re = 0) → (¬ ∃ q : ℚ, u.im = (q : ℝ) * Real.pi) →
      (∃ r : ℚ, r ≠ 0 ∧
        IsAlgebraic ℚ ((Real.pi * (u.im + (r : ℝ) * Real.pi) : ℝ) : ℂ)) →
      Transcendental ℚ (Complex.exp u) := by
  intro u hu ha
  intros
  exact (DiazModulus.diaz_of_schanuel (fun n x hx => OAI.NumberTheory.Transcendence.schanuel n x hx)) u hu ha
