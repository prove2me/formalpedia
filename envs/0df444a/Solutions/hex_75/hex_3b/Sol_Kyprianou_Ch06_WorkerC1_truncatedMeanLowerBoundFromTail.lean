-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.truncatedMeanLowerBoundFromTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:29:18.373987+00:00
-- url     : https://prove2.me/submissions/674a7ca7-17c7-43b5-8049-0463e1eb4cfe

import Mathlib
set_option autoImplicit false
open MeasureTheory

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (V Z B : Omega → Real) (t : Real)
    (hV : Integrable V P) (hZ : Integrable Z P) (hB : Integrable B P)
    (hdecomp : ∀ᵐ w ∂P, V w = Z w + B w)
    (hmean : (∫ w, V w ∂P) = 1)
    (hBbound : (∫ w, B w ∂P) ≤ Real.exp (-t)) :
    1 - Real.exp (-t) ≤ (∫ w, Z w ∂P) := by
  have hEq : (∫ w, V w ∂P) = (∫ w, Z w ∂P) + (∫ w, B w ∂P) := by
    have hcong : (∫ w, V w ∂P) = (∫ w, (Z w + B w) ∂P) :=
      integral_congr_ae hdecomp
    rw [hcong, integral_add hZ hB]
  linarith
