-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateCrossingKernelMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:00:22.653108+00:00
-- url     : https://prove2.me/submissions/db4b28c2-4595-46a5-beea-04e4499f8637

import Mathlib
import Theorems.hex_a3.hex_31.Thm_Kyprianou_Ch05_predictableTimeCoordinateV1
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Theorems.hex_8e.hex_1f.Thm_Kyprianou_Ch05_bivariateCrossingIndicatorMeasurableV1
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    (Pi : Measure (ℝ × ℝ)) [SigmaFinite Pi]
    (x : ℝ) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    Measurable (fun p : ℝ × ℝ =>
      ∫⁻ z : ℝ × ℝ, if z.1 ∈ T ∧ p.1 ∈ S ∧ x-p.2 ∈ B ∧
        p.2+z.2-x ∈ A ∧ p.2 ≤ x ∧ x < p.2+z.2
      then (1 : ENNReal) else 0 ∂Pi) := by
  classical
  exact (bivariateCrossingIndicatorMeasurableV1 x T S B A hT hS hB hA).lintegral_prod_right'
