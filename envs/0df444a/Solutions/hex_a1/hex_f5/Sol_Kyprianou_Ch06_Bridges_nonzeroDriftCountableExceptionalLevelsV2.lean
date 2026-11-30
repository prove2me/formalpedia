-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.nonzeroDriftCountableExceptionalLevelsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:21:18.345286+00:00
-- url     : https://prove2.me/submissions/6c37937a-088f-4f3c-a96c-b76bdedcc59d

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false
theorem solution (A : Nat → Set Real) (hA : ∀ n, (A n).Countable)
    (d x : Real) (hd : d ≠ 0) :
    ∀ᵐ t ∂(volume : Measure Real), ∀ n, x-d*t ∉ A n := by
  have hC : (⋃ n, (fun y : Real => (x-y)/d) '' A n).Countable :=
    Set.countable_iUnion fun n => (hA n).image _
  have hz : volume (⋃ n, (fun y : Real => (x-y)/d) '' A n) = 0 :=
    hC.measure_zero _
  have hAE : ∀ᵐ t ∂(volume : Measure Real), t ∉ ⋃ n, (fun y : Real => (x-y)/d) '' A n := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hz
  filter_upwards [hAE] with t ht
  intro n hn
  apply ht
  apply mem_iUnion.mpr
  refine ⟨n, x-d*t, hn, ?_⟩
  apply (div_eq_iff hd).mpr
  ring
