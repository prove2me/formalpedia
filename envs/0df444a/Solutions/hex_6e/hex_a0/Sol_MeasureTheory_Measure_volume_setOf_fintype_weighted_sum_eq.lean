-- Prove2me | solution 1 for MeasureTheory.Measure.volume_setOf_fintype_weighted_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:52.17948+00:00
-- url     : https://prove2.me/submissions/feb3ad01-5875-421a-9e71-c5f8c3b2f197

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_1c.hex_36.Def_StdSimplexMeasure_FiniteDimensionalHyperplane
public import Theorems.hex_3e.hex_eb.Thm_MeasureTheory_Measure_pi_weighted_hyperplane

set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasurableEquiv
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace MeasureTheory.Measure
theorem _root_.solution {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (i : ι) (hi : a i ≠ 0) (c : ℝ) :
    volume {x : ι → ℝ | ∑ j, a j * x j = c} = 0 := by
  rw [volume_pi]
  exact pi_weighted_hyperplane (fun _ : ι ↦ (volume : Measure ℝ)) a i hi c
end MeasureTheory.Measure
