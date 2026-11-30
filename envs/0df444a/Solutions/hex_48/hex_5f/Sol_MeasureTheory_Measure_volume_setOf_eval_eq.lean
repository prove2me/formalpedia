-- Prove2me | solution 1 for MeasureTheory.Measure.volume_setOf_eval_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:52.647066+00:00
-- url     : https://prove2.me/submissions/252cf0df-ae0d-4db4-b5fb-71c80da1f6f0

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_1c.hex_36.Def_StdSimplexMeasure_FiniteDimensionalHyperplane

set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasurableEquiv
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace MeasureTheory.Measure
theorem _root_.solution {ι : Type*} [Fintype ι] (i : ι) (c : ℝ) :
    volume {x : ι → ℝ | x i = c} = 0 := by
  rw [volume_pi]
  exact pi_hyperplane (fun _ : ι ↦ (volume : Measure ℝ)) i c
end MeasureTheory.Measure
