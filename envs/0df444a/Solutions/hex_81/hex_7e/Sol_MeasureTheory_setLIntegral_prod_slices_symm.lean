-- Prove2me | solution 1 for MeasureTheory.setLIntegral_prod_slices_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:21:50.230124+00:00
-- url     : https://prove2.me/submissions/248a08c0-9f6c-4f2d-99d9-fa4ebac8a033

module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Theorems.hex_5a.hex_05.Thm_MeasureTheory_setLIntegral_prod_slices
section
open MeasureTheory Set
public section
noncomputable section
namespace MeasureTheory
private theorem indicator_swap {α β γ : Type*} [Zero γ] (T : Set (α × β)) (f : α × β → γ) :
    (fun q : β × α ↦ T.indicator f q.swap) =
      (Prod.swap ⁻¹' T).indicator (fun q ↦ f q.swap) := by
  classical
  ext q
  rw [Set.indicator_apply, Set.indicator_apply]
  exact if_congr Set.mem_preimage.symm rfl rfl
variable {α : Type*} [MeasurableSpace α]
end MeasureTheory
end
end
end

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
      ∫⁻ y, ∫⁻ x in Prod.mk y ⁻¹' (Prod.swap ⁻¹' T), f (x, y) ∂μ ∂ν := by
  have hS : MeasurableSet (Prod.swap ⁻¹' T) := hT.preimage measurable_swap
  have hf' : AEMeasurable (fun q : β × α ↦ f q.swap)
      ((ν.prod μ).restrict (Prod.swap ⁻¹' T)) := by
    refine AEMeasurable.comp_measurable ?_ measurable_swap
    convert hf
    rw [← Measure.restrict_map measurable_swap hT, Measure.prod_swap]
  rw [← lintegral_indicator hT, ← lintegral_prod_swap, indicator_swap T f,
    lintegral_indicator hS]
  exact setLIntegral_prod_slices (Prod.swap ⁻¹' T) hS (fun q ↦ f q.swap) hf'
end MeasureTheory
