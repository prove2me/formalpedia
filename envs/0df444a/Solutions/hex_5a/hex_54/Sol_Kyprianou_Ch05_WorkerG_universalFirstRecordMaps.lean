-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.universalFirstRecordMaps
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:53.849107+00:00
-- url     : https://prove2.me/submissions/d612d6f9-c38c-404c-90ab-f9a0008160ea

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_e1.hex_10.Thm_Kyprianou_Ch04_exercise49RationalClockEqV3
import Theorems.hex_39.hex_25.Thm_Kyprianou_Ch04_exercise49RationalClockMeasurableV3

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open Kyprianou.Ch05

theorem solution :
    ∃ c : (NNReal → ℝ) → WithTop NNReal,
    ∃ j : (NNReal → ℝ) → ℝ,
    ∃ R : (NNReal → ℝ) → (NNReal → ℝ),
      Measurable c ∧ Measurable j ∧ Measurable R ∧
      ∀ z : NNReal → ℝ, z 0 = 0 →
        (∀ t, ContinuousWithinAt z (Ici t) t) →
        c z = sInf {v : WithTop NNReal | ∃ t : NNReal,
          v = ↑t ∧ 0 < t ∧ z t < 0} ∧
        j z = -z ((c z).untopD 0) ∧
        R z = fun u => z ((c z).untopD 0+u)-z ((c z).untopD 0) := by
  classical
  obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let c : (NNReal → ℝ) → WithTop NNReal := fun z => ⨅ q : ℚ,
    if 0 < (q : ℝ) ∧ z (Real.toNNReal q) < 0 then
      (↑(Real.toNNReal q) : WithTop NNReal) else ⊤
  have hc : Measurable c :=
    Kyprianou.Ch04.exercise49RationalClockMeasurableV3
      (fun t (z : NNReal → ℝ) => z t) measurable_pi_apply
  let f : (NNReal → ℝ) → NNReal := fun z => (c z).untopD 0
  have hf : Measurable f := (WithTop.measurable_untopD 0).comp hc
  let j : (NNReal → ℝ) → ℝ := fun z => -E (z,f z)
  let R : (NNReal → ℝ) → (NNReal → ℝ) := fun z u =>
    E (z,f z+u)-E (z,f z)
  have hj : Measurable j := (hE.comp (measurable_id.prodMk hf)).neg
  have hR : Measurable R := measurable_pi_iff.mpr fun u =>
    (hE.comp (measurable_id.prodMk (hf.add_const u))).sub
      (hE.comp (measurable_id.prodMk hf))
  refine ⟨c,j,R,hc,hj,hR,?_⟩
  intro z hz hr
  refine ⟨(Kyprianou.Ch04.exercise49RationalClockEqV3 z (by rw [hz]) hr).symm,?_,?_⟩
  · simp only [j, f, hEval z hr]
  · funext u
    simp only [R, f, hEval z hr]
