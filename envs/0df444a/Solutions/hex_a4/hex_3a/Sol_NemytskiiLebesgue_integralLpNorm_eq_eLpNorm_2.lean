-- Prove2me | solution 2 for NemytskiiLebesgue.integralLpNorm_eq_eLpNorm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:59:04.18617+00:00
-- url     : https://prove2.me/submissions/a2b999d1-1b0a-42fb-b5ad-fafaa4653153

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
theorem solution {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {f : Ω → E} {p : ℝ≥0∞} {μ : Measure Ω}
    (hf : AEStronglyMeasurable f μ) : integralLpNorm f p μ = eLpNorm f p μ := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
