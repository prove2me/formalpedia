-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.defectiveCrossingCellMass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:24.015251+00:00
-- url     : https://prove2.me/submissions/88a83c3a-1e9a-43a3-ac4d-727830714b8a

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
import Theorems.hex_db.hex_d6.Thm_Kyprianou_Ch05_renewalCrossingProductKernelV1

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Measure ℝ) [SFinite F] (r : ENNReal)
    (S J : ℕ → Ω → ℝ) (D : ℕ → Set Ω)
    (hmS : ∀ n, Measurable (S n)) (hmJ : ∀ n, Measurable (J n))
    (hLaw : ∀ n, (P.restrict (D n)).map (fun w => (S n w, J n w)) =
      (r^(n+1) • renewalConvolutionPower F n).prod F)
    (x : ℝ) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hApos : A ⊆ Ioi 0) (n : ℕ) :
    P ({w | S n w ∈ Icc 0 x ∧ J n w-(x-S n w) ∈ A ∧ x-S n w ∈ B} ∩ D n) =
      r^(n+1) * renewalJointKernel (renewalConvolutionPower F n) F x A B := by
  let C : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 x ∧
    p.2-(x-p.1) ∈ A ∧ x-p.1 ∈ B}
  have hC : MeasurableSet C :=
    (measurable_fst measurableSet_Icc).inter
      (((measurable_snd.sub (measurable_const.sub measurable_fst)) hA).inter
        ((measurable_const.sub measurable_fst) hB))
  have h := congrArg (fun m : Measure (ℝ × ℝ) => m C) (hLaw n)
  rw [Measure.map_apply ((hmS n).prodMk (hmJ n)) hC,
    Measure.restrict_apply (((hmS n).prodMk (hmJ n)) hC),
    Measure.prod_smul_left, Measure.smul_apply] at h
  change P ({w | S n w ∈ Icc 0 x ∧
    J n w-(x-S n w) ∈ A ∧ x-S n w ∈ B} ∩ D n) =
    r^(n+1) * ((renewalConvolutionPower F n).prod F) C at h
  rw [h]
  congr 1
  exact renewalCrossingProductKernelV1 (renewalConvolutionPower F n) F x A B hA hB hApos
