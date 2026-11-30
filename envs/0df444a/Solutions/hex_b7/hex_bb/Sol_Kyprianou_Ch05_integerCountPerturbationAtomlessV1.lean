-- Prove2me | solution 1 for Kyprianou.Ch05.integerCountPerturbationAtomlessV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:06:18.3778+00:00
-- url     : https://prove2.me/submissions/7d3b6e07-1bd6-41f4-b8c9-842b784e5c5b

import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false
/-- A countable-valued independent perturbation preserves atomlessness. -/
theorem solution
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → ℝ) (N : Λ → ℕ) (c : ℝ)
    (hf : Measurable f) (ha : ∀ x : ℝ, P {w | f w = x} = 0) :
    ∀ x : ℝ, (P.prod Q) {w : Ω × Λ | f w.1 - c * (N w.2 : ℝ) = x} = 0 := by
  intro x
  let A (k : ℕ) : Set Ω := {w | f w = x + c * (k : ℝ)}
  have hnull (k : ℕ) : (P.prod Q) (A k ×ˢ (univ : Set Λ)) = 0 := by
    rw [Measure.prod_prod, ha (x + c * (k : ℝ)), zero_mul]
  apply measure_mono_null (t := ⋃ k, A k ×ˢ (univ : Set Λ)) ?_
    (measure_iUnion_null hnull)
  intro w hw
  change f w.1 - c * (N w.2 : ℝ) = x at hw
  refine mem_iUnion.mpr ⟨N w.2, ?_⟩
  exact ⟨sub_eq_iff_eq_add.mp hw, mem_univ _⟩

