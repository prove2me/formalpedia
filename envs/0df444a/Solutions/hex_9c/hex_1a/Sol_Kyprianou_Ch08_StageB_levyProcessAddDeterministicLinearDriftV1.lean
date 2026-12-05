-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.levyProcessAddDeterministicLinearDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:41:35.181061+00:00
-- url     : https://prove2.me/submissions/3cd365a0-e247-4cbc-b3bb-6ef3231c47b5

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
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
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : ProbabilityTheory.IsLevyProcess X P) (c : ℝ) :
    ProbabilityTheory.IsLevyProcess (fun t w => X t w + c*(t : ℝ)) P := by
  let Y := fun (t : ℝ≥0) (w : Ω) => X t w + c*(t : ℝ)
  have hDiff (s t : ℝ≥0) : increment Y s t =
      fun w => increment X s t w + c*((t : ℝ)-s) := by
    funext w
    dsimp [Y,increment]
    ring
  have hc : Continuous (fun t : ℝ≥0 => c*(t : ℝ)) :=
    continuous_const.mul NNReal.continuous_coe
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext w
    simp [hX.start_zero]
  · intro n ts hts
    change iIndepFun (fun k : Fin n => increment Y (ts k.castSucc) (ts k.succ)) P
    have hi := (hX.indep_increments n ts hts).comp
      (fun (i : Fin n) (z : ℝ) => z+c*((ts i.succ : ℝ)-(ts i.castSucc : ℝ)))
      (fun i => measurable_id.add measurable_const)
    simpa only [hDiff, Function.comp_def] using hi
  · intro s t
    change IdentDistrib (increment Y s (s+t)) (increment Y 0 t) P P
    have hh := (hX.stationary_increments s t).comp
      (show Measurable (fun z : ℝ => z+c*(t : ℝ)) from measurable_id.add measurable_const)
    simpa only [hDiff, NNReal.coe_add, NNReal.coe_zero, add_sub_cancel_left, sub_zero,
      Function.comp_def] using hh
  · filter_upwards [hX.cadlag_ae] with w hw
    intro t
    obtain ⟨hr,l,hl⟩ := hw t
    exact ⟨hr.add hc.continuousWithinAt, l+c*(t : ℝ), hl.add hc.continuousWithinAt⟩
