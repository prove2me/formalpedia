-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.liveRecordMassOfMarginal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:37.97276+00:00
-- url     : https://prove2.me/submissions/a5d99256-a78a-431e-8c1c-259c089e5b7a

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
import Theorems.hex_c4.hex_a6.Thm_Kyprianou_Ch04_convolutionPowerPreservesProbability

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open Kyprianou.Ch05

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ENNReal) (F : Measure ℝ) [IsProbabilityMeasure F]
    (D : ℕ → Set Ω) (S : ℕ → Ω → ℝ) (hmS : ∀ n, Measurable (S n))
    (hLaw : ∀ n, (P.restrict (D n)).map (S n) = r^n • renewalConvolutionPower F n) :
    ∀ n, P (D n) = r^n := by
  intro n
  have h := congrArg (fun m : Measure ℝ => m univ) (hLaw n)
  rw [Measure.map_apply (hmS n) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.smul_apply] at h
  let hF : IsProbabilityMeasure (renewalConvolutionPower F n) :=
    Kyprianou.Ch04.convolutionPowerPreservesProbability F n
  simpa [smul_eq_mul] using h
