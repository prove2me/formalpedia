-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.defectiveRecordKernelFromLiveCells
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:50:19.204607+00:00
-- url     : https://prove2.me/submissions/93b4305f-023b-4141-b99c-45eb00d20046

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
import Theorems.hex_33.hex_7f.Thm_Kyprianou_Ch05_WorkerG_defectiveKernelWeightedSum
import Theorems.hex_49.hex_b4.Thm_Kyprianou_Ch05_WorkerG_defectiveCrossingCellMass

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Measure ℝ) [SFinite F] (r : ENNReal)
    (S J : ℕ → Ω → ℝ) (D : ℕ → Set Ω)
    (hmS : ∀ n, Measurable (S n)) (hmJ : ∀ n, Measurable (J n))
    (hmD : ∀ n, MeasurableSet (D n))
    (hLaw : ∀ n, (P.restrict (D n)).map (fun w => (S n w, J n w)) =
      (r^(n+1) • renewalConvolutionPower F n).prod F)
    (x : ℝ) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hApos : A ⊆ Ioi 0)
    (E : Set Ω)
    (hUnion : E =ᵐ[P] ⋃ n : ℕ, ({w | S n w ∈ Icc 0 x ∧
      J n w-(x-S n w) ∈ A ∧ x-S n w ∈ B} ∩ D n))
    (hDisj : Pairwise (AEDisjoint P on (fun n : ℕ => ({w | S n w ∈ Icc 0 x ∧
      J n w-(x-S n w) ∈ A ∧ x-S n w ∈ B} ∩ D n)))) :
    P E = r * renewalJointKernel
      (Measure.sum (fun n : ℕ => r^n • renewalConvolutionPower F n)) F x A B := by
  classical
  let C (n : ℕ) : Set Ω := {w | S n w ∈ Icc 0 x ∧
      J n w-(x-S n w) ∈ A ∧ x-S n w ∈ B} ∩ D n
  have hmC (n : ℕ) : MeasurableSet (C n) :=
    ((hmS n measurableSet_Icc).inter
      ((((hmJ n).sub (measurable_const.sub (hmS n))) hA).inter
        ((measurable_const.sub (hmS n)) hB))).inter (hmD n)
  rw [measure_congr hUnion, measure_iUnion₀ hDisj (fun n => (hmC n).nullMeasurableSet),
    Kyprianou.Ch05.WorkerG.defectiveKernelWeightedSum]
  congr 1
  funext n
  exact Kyprianou.Ch05.WorkerG.defectiveCrossingCellMass P F r S J D hmS hmJ hLaw x A B hA hB hApos n
