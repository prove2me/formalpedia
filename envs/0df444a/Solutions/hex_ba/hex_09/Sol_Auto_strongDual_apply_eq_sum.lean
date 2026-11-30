-- Prove2me | solution 1 for Auto.strongDual_apply_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:40:11.477133+00:00
-- url     : https://prove2.me/submissions/67bd1df4-0161-4009-957d-a30d83bf4dff

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{n : ℕ} (f : StrongDual ℝ (Fin n → ℝ))
    (x : Fin n → ℝ) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  conv_lhs => rw [show x = ∑ i, x i • (Pi.single i 1 : Fin n → ℝ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  simp [map_smul, mul_comm]
