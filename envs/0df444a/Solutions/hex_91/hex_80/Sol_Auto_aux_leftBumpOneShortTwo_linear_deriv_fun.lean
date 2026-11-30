-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_linear_deriv_fun
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:35:59.227306+00:00
-- url     : https://prove2.me/submissions/99150ef9-1376-46c4-8ad5-46182505e380

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution:
    deriv (fun y : ℝ => 2 * Real.pi * Complex.I * (y : ℂ)) =
      fun _ : ℝ => 2 * Real.pi * Complex.I := by
  funext y
  have := ((hasDerivAt_id y).ofReal_comp).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  simpa using this.deriv
