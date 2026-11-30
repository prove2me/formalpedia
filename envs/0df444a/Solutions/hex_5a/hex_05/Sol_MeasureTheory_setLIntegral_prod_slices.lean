-- Prove2me | solution 1 for MeasureTheory.setLIntegral_prod_slices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:11.948798+00:00
-- url     : https://prove2.me/submissions/4cb7b9de-30f6-4d3c-a06f-618dec288406

module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices

set_option autoImplicit true
@[expose] public section
open MeasureTheory Set
public section
noncomputable section
open MeasureTheory
namespace MeasureTheory
theorem _root_.solution
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (T : Set (α × β)) (hT : MeasurableSet T)
    (f : α × β → ENNReal) (hf : AEMeasurable f ((μ.prod ν).restrict T)) :
    ∫⁻ p in T, f p ∂μ.prod ν =
      ∫⁻ x, ∫⁻ y in Prod.mk x ⁻¹' T, f (x, y) ∂ν ∂μ := by
  rw [← lintegral_indicator hT]
  rw [lintegral_prod _ ((aemeasurable_indicator_iff hT).mpr hf)]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_indicator (measurable_prodMk_left hT)]
  exact lintegral_congr fun y ↦ rfl
end MeasureTheory
