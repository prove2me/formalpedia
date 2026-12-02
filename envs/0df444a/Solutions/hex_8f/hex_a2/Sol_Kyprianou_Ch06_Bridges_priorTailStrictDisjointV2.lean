-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorTailStrictDisjointV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T17:03:22.177583+00:00
-- url     : https://prove2.me/submissions/6c3e1e6b-cab0-4680-84a3-92bcddc5d215

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (mu : Measure (NNReal × WithTop NNReal)) (s : NNReal) :
    (mu.restrict {a : NNReal × WithTop NNReal | a.1 ≤ s}).restrict {a : NNReal × WithTop NNReal | s < a.1} = 0 := by
  have hA : MeasurableSet {a : NNReal × WithTop NNReal | a.1 ≤ s} := by
    exact measurable_fst measurableSet_Iic
  have hB : MeasurableSet {a : NNReal × WithTop NNReal | s < a.1} := by
    exact measurable_fst measurableSet_Ioi
  have hle_refl : s ≤ s := by
    exact le_refl s
  have hrr : {a : NNReal × WithTop NNReal | s < a.1} ∩ {a : NNReal × WithTop NNReal | a.1 ≤ s} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨h2, h1⟩ := hx
    have hlt : s < s := by
      exact lt_of_lt_of_le h2 h1
    exact lt_irrefl s hlt
  have hrr2 : {a : NNReal × WithTop NNReal | a.1 ≤ s} ∩ {a : NNReal × WithTop NNReal | s < a.1} = ∅ := by
    rw [Set.inter_comm]
    exact hrr
  have hrewrite : (mu.restrict {a : NNReal × WithTop NNReal | a.1 ≤ s}).restrict {a : NNReal × WithTop NNReal | s < a.1} =
      mu.restrict ({a : NNReal × WithTop NNReal | s < a.1} ∩ {a : NNReal × WithTop NNReal | a.1 ≤ s}) := by
    exact MeasureTheory.Measure.restrict_restrict hB
  have hmem1 : ∀ x : NNReal × WithTop NNReal, x ∈ {a : NNReal × WithTop NNReal | a.1 ≤ s} → x.1 ≤ s := by
    intro x hx
    exact hx
  have hmem2 : ∀ x : NNReal × WithTop NNReal, x ∈ {a : NNReal × WithTop NNReal | s < a.1} → s < x.1 := by
    intro x hx
    exact hx
  have hcomp1 : s ≤ s ∧ s ≤ s := by
    exact ⟨le_refl s, le_refl s⟩
  have hcomp2 : ∀ x : NNReal × WithTop NNReal, x.1 ≤ s → s < x.1 → False := by
    intro x h1 h2
    exact lt_irrefl s (lt_of_lt_of_le h2 h1)
  have hempty : mu.restrict (∅ : Set (NNReal × WithTop NNReal)) = 0 := by
    exact MeasureTheory.Measure.restrict_empty
  rw [hrewrite, hrr, hempty]
