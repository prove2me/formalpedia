-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.TailShiftMapMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:43.540885+00:00
-- url     : https://prove2.me/submissions/ebb552a9-4e0a-4d0e-9c29-21c20557a4b9

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal
theorem solution (E : Type) [MeasurableSpace E] (s : NNReal) : Measurable (fun a : NNReal × E => (a.1 - s, a.2)) ∧ (∀ a : NNReal × E, s ≤ a.1 → (a.1 - s) + s = a.1) ∧ (∀ a : NNReal × E, s < a.1 → 0 < a.1 - s) ∧ (∀ a : NNReal × E, s ≤ a.1 → 0 ≤ a.1 - s ∧ a.1 - s ≤ a.1) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
