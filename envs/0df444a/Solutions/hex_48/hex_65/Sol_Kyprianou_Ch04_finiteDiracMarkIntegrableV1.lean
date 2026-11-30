-- Prove2me | solution 1 for Kyprianou.Ch04.finiteDiracMarkIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:15:05.914804+00:00
-- url     : https://prove2.me/submissions/07e67942-f406-46e6-ade9-151d5228f484

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
open MeasureTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false
/-- Every real-valued function is integrable against a finite sum of point masses. -/
theorem solution (F : Finset (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) :
    Integrable g (∑ p ∈ F, Measure.dirac p) := by
  exact integrable_finsetSum_measure.mpr (fun p _ => integrable_dirac (by simp))
