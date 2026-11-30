-- Prove2me | solution 1 for MeasureTheory.Measure.volume_setOf_fintype_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:41.214083+00:00
-- url     : https://prove2.me/submissions/3b554a0e-95cf-4eed-ad48-dd46c20b485e

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_1c.hex_36.Def_StdSimplexMeasure_FiniteDimensionalHyperplane
public import Theorems.hex_6e.hex_a0.Thm_MeasureTheory_Measure_volume_setOf_fintype_weighted_sum_eq

set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasurableEquiv
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace MeasureTheory.Measure
theorem _root_.solution {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    volume {x : ι → ℝ | ∑ i, x i = c} = 0 := by
  classical
  let i : ι := Classical.choice inferInstance
  rw [show {x : ι → ℝ | ∑ j, x j = c} =
      {x | ∑ j, (1 : ℝ) * x j = c} by ext x; simp]
  exact volume_setOf_fintype_weighted_sum_eq (fun _ : ι ↦ 1) i one_ne_zero c
end MeasureTheory.Measure
