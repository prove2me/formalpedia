-- Prove2me | solution 1 for Kyprianou.Ch05.passageExponentGeKillingV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:38:57.1048+00:00
-- url     : https://prove2.me/submissions/b1e5bc53-ba40-41fd-b5e0-bc1663210eb9

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The killed Laplace exponent is bounded below by its killing rate for nonnegative arguments, from positivity of the drift and jump terms. -/
theorem solution (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (beta : ℝ) (hb : 0 ≤ beta) : eta ≤ Phi beta := by
  have hd : 0 ≤ d := hTriplet.2.1
  have hj : 0 ≤ ∫ z in Ioi (0 : ℝ),
      (1 - Real.exp (-beta * z)) ∂Pi := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro z hz
    have hz' : 0 ≤ z := le_of_lt hz
    have harg : -beta * z ≤ 0 := by
      nlinarith [mul_nonneg hb hz']
    have hexp : Real.exp (-beta * z) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr harg
    linarith
  rw [hTriplet.2.2.2.2 beta hb]
  linarith [mul_nonneg hd hb]

