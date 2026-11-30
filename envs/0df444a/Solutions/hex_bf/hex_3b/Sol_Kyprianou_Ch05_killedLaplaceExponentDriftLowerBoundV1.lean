-- Prove2me | solution 1 for Kyprianou.Ch05.killedLaplaceExponentDriftLowerBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:57:50.84473+00:00
-- url     : https://prove2.me/submissions/0b837bb2-4cad-4b91-ad27-e26c24afc080

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (theta : ℝ) (htheta : 0 ≤ theta) :
    eta+d*theta ≤ Phi theta  := by
  rw [hTriplet.2.2.2.2 theta htheta]
  apply le_add_of_nonneg_right
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := Pi) measurableSet_Ioi] with z hz
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr htheta) hz.le))
