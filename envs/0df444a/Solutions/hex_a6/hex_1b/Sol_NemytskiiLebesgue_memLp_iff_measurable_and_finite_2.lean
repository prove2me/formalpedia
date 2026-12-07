-- Prove2me | solution 2 for NemytskiiLebesgue.memLp_iff_measurable_and_finite
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:00.489081+00:00
-- url     : https://prove2.me/submissions/b4ef752c-50de-473c-afe0-813761411f55

module
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Cases
public import Mathlib.Tactic.Have
public import Definitions.hex_c1.hex_4a.Def_LeanPool_NemytskiiLebesgue_Basic
set_option autoImplicit true
@[expose] public section
public section
open NemytskiiLebesgue
open scoped NemytskiiLebesgue
open MeasureTheory
open scoped ENNReal
open scoped ENNReal
open scoped RealInnerProductSpace
open MeasureTheory
theorem solution
    {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [ENorm E]
    {μ : Measure Ω} {p : ℝ≥0∞} {f : Ω → E} :
    MemLp f p μ ↔ AEStronglyMeasurable f μ ∧ eLpNorm f p μ < ⊤ := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
