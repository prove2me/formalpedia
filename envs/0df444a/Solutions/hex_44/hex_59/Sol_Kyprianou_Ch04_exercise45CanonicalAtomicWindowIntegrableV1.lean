-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45CanonicalAtomicWindowIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:25:00.286564+00:00
-- url     : https://prove2.me/submissions/a6add259-ee74-4b7d-b2ce-2d26390c4003

import Mathlib.MeasureTheory.Function.L1Space.Integrable
open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

/-- A finite sum of unit marked Dirac masses integrates the mark coordinate. -/
theorem solution (μ : Measure (ℝ × ℝ)) (F : Finset (ℝ × ℝ))
    (hF : μ = ∑ p ∈ F, Measure.dirac p) :
    Integrable Prod.snd μ := by
  rw [hF]
  exact integrable_finsetSum_measure.mpr (fun p _ => integrable_dirac (by simp))
