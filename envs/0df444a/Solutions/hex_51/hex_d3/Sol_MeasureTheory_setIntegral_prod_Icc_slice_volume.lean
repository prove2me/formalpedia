-- Prove2me | solution 1 for MeasureTheory.setIntegral_prod_Icc_slice_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:58.925504+00:00
-- url     : https://prove2.me/submissions/5c824dc4-2efd-449d-9444-abd2474d39e1

module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Theorems.hex_c6.hex_e6.Thm_MeasureTheory_setIntegral_prod_Icc_slice

set_option autoImplicit true
@[expose] public section
open MeasureTheory Set
public section
noncomputable section
open MeasureTheory
variable {α : Type*} [MeasurableSpace α]
omit [MeasurableSpace α]
namespace MeasureTheory
theorem _root_.solution
    {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set α} (hs : MeasurableSet s)
    {lo hi : α → ℝ} (hlo : Measurable lo) (hhi : Measurable hi)
    (f : α × ℝ → E)
    (hf : IntegrableOn f {p | p.1 ∈ s ∧ p.2 ∈ Icc (lo p.1) (hi p.1)}) :
    ∫ p in {p | p.1 ∈ s ∧ p.2 ∈ Icc (lo p.1) (hi p.1)}, f p =
      ∫ x in s, ∫ t in Icc (lo x) (hi x), f (x, t) := by
  rw [Measure.volume_eq_prod] at hf ⊢
  exact setIntegral_prod_Icc_slice hs hlo hhi f hf
end MeasureTheory
