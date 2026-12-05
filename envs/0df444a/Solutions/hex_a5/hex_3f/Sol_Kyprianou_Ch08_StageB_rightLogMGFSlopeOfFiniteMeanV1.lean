-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.rightLogMGFSlopeOfFiniteMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:44:06.802952+00:00
-- url     : https://prove2.me/submissions/449383ef-84fc-47f6-898f-e1d66113e38c

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_b6.hex_be.Thm_Kyprianou_Ch06_finiteMeanRightMGFSlope
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Integrable X P) (hExp : Integrable (fun w => Real.exp (X w)) P) :
    Tendsto (fun b : ℝ => Real.log (∫ w, Real.exp (b * X w) ∂P) / b)
      (𝓝[>] 0) (𝓝 (∫ w, X w ∂P)) := by
  let M : ℝ → ℝ := fun b => ∫ w, Real.exp (b * X w) ∂P
  have hM0 : M 0 = 1 := by simp [M]
  have hd : HasDerivWithinAt M (∫ w, X w ∂P) (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mpr
    simpa only [slope_fun_def_field, sub_zero, hM0] using
      Kyprianou.Ch06.finiteMeanRightMGFSlope P X hX hExp
  have hh := hd.log (by rw [hM0]; exact one_ne_zero)
  have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hh
  simpa only [slope_fun_def_field, hM0, Real.log_one, sub_zero, div_one] using hs
