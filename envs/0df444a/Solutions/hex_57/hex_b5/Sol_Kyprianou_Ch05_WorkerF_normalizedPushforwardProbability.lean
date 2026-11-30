-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.normalizedPushforwardProbability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:23:33.177994+00:00
-- url     : https://prove2.me/submissions/2324e8b8-055b-4832-bbbb-ae32780bcf3b

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- Normalising a nonzero finite restriction and mapping an a.e. measurable variable gives a probability measure. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (f : Ω → ℝ)
    (hf : AEMeasurable f (P.restrict E))
    (h0 : P E ≠ 0) (ht : P E ≠ ⊤) :
    IsProbabilityMeasure ((P E)⁻¹ • Measure.map f (P.restrict E)) := by
  constructor
  rw [Measure.smul_apply, Measure.map_apply_of_aemeasurable hf MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 ht
