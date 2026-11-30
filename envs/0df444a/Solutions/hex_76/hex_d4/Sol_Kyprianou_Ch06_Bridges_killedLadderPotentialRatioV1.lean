-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.killedLadderPotentialRatioV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:03:33.382879+00:00
-- url     : https://prove2.me/submissions/9e4d1692-282b-4697-839d-a149b47a6881

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Set
set_option autoImplicit false

/-- The complex exponential potential of a killed ladder process. -/
theorem solution (killing exponent : Complex) (hExponent : 0 < exponent.re) :
    killing * (∫ s in Ioi (0 : Real), Complex.exp (-(s : Complex) * exponent)) =
      killing / exponent := by
  have hneg : (-exponent).re < 0 := by simp; linarith
  rw [show (fun s : Real => Complex.exp (-(s : Complex) * exponent)) =
      (fun s : Real => Complex.exp ((-exponent) * (s : Complex))) by
        funext s; congr 1; ring]
  rw [integral_exp_mul_complex_Ioi hneg]
  simp [div_eq_mul_inv]
