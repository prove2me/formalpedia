-- Prove2me | solution 2 for MeasureTheory.ProbabilityMeasure.characteristicFun_eq_fourierTransform
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:48:38.026608+00:00
-- url     : https://prove2.me/submissions/5d895dc5-4d7e-46a2-9249-3ec2bc95d167

import Mathlib
import Definitions.hex_c9.hex_ff.Def_LeanLevy_Probability_Characteristic
open MeasureTheory Complex ComplexConjugate MeasureTheory.ProbabilityMeasure
theorem solution (μ : ProbabilityMeasure ℝ) (ξ : ℝ) :
    characteristicFun μ ξ = FiniteMeasure.fourierTransform μ.toFiniteMeasure ξ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
