-- Prove2me | solution 2 for OAI.PiExponent.DeterminantContradiction.simplex_slice_integral_eq_indicator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:32.928987+00:00
-- url     : https://prove2.me/submissions/81ee6f08-1e6d-4bf7-b6a3-ba9863ea728a

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open scoped BigOperators
theorem solution (n : Nat) (T : Real) (hT : 0 < T) : (∫⁻ t in Set.Ioo (0 : Real) T, MeasureTheory.volume {y : Fin n → Real | (∀ i, 0 ≤ y i) ∧ (∑ i, y i) < T - t} ∂MeasureTheory.volume) = (∫⁻ t : Real, Set.indicator (Set.Ioo (0 : Real) T) (fun u : Real => MeasureTheory.volume {y : Fin n → Real | (∀ i, 0 ≤ y i) ∧ (∑ i, y i) < T - u}) t ∂MeasureTheory.volume) := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
