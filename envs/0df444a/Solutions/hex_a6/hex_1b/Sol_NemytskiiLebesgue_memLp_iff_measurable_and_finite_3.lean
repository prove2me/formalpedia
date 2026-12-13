-- Prove2me | solution 3 for NemytskiiLebesgue.memLp_iff_measurable_and_finite
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:12.580093+00:00
-- url     : https://prove2.me/submissions/55b4d266-e99b-492b-9318-1da00794a636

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold MemLp; try unfold AEStronglyMeasurable; try unfold eLpNorm; first | fun_prop | continuity | measurability | simp_all | aesop)
