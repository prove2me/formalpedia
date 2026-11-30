-- Prove2me | solution 1 for MeasureTheory.continuous_finSimplexPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:06.97177+00:00
-- url     : https://prove2.me/submissions/dfda2eaf-e5ae-4562-b6a5-8fdd5f1fb249

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
attribute [local fun_prop] Convexity.StdSimplex.continuous_map



set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
public section
noncomputable section
open MeasureTheory
namespace MeasureTheory
theorem _root_.solution : Continuous (finSimplexPoint (n := n)) := by
  unfold finSimplexPoint
  fun_prop
end MeasureTheory
