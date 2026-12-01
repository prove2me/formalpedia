-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.restrictRestrictSelfMeasV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:01:46.834878+00:00
-- url     : https://prove2.me/submissions/ce7c0663-f44e-4c10-9619-da8e0a9efef9

import Mathlib
set_option autoImplicit false
open MeasureTheory

theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) (S : Set α) (hS : MeasurableSet S) : (μ.restrict S).restrict S = μ.restrict S := by
  calc (μ.restrict S).restrict S
      = μ.restrict (S ∩ S) := Measure.restrict_restrict hS
    _ = μ.restrict S := by rw [Set.inter_self]
