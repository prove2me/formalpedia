-- Prove2me | solution 3 for ProbabilityTheory.measurable_one_sub_sinc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:19.489176+00:00
-- url     : https://prove2.me/submissions/84092c06-e103-412a-b228-321f5c46a01d

import Init
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Definitions.hex_ea.hex_a2.Def_LeanLevy_Levy_CharacteristicExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_26.hex_67.Def_LeanLevy_Levy_LevyKhintchineProof
import Definitions.hex_0e.hex_1f.Def_LeanLevy_Levy_LevyKhintchineUniqueness
open MeasureTheory Complex ComplexConjugate Set Filter Topology Finset ProbabilityTheory
open scoped NNReal ENNReal
theorem solution :
    Measurable fun x : ℝ => ENNReal.ofReal (1 - Real.sinc x) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ENNReal.ofReal; try unfold Real.sinc; first | fun_prop | continuity | measurability | simp_all | aesop)
