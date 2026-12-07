-- Prove2me | solution 2 for ProbabilityTheory.measurable_sigmaCurry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:40.705526+00:00
-- url     : https://prove2.me/submissions/1f5cf86b-0078-4cf6-b93f-cc9f332d7a77

module
public import Mathlib.Probability.Independence.Basic
public import Definitions.hex_3b.hex_13.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Probability_Independence_Kernel_IndepFun
public import Definitions.hex_9c.hex_a7.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Probability_Independence_Basic
set_option autoImplicit true
@[expose] public section
public section
open Function MeasureTheory MeasurableSpace Measure Set
open scoped MeasureTheory ENNReal
open ProbabilityTheory
variable {ι Ω : Type*} {κ : ι → Type*} {α : ∀ i,
  κ i → Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [m : ∀ i j, MeasurableSpace (α i j)] {f : ∀ i j, Ω → α i j}
theorem solution :
    Measurable (Sigma.curry : (∀ ij : Σ i, κ i, α ij.1 ij.2) → ∀ i j, α i j) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
