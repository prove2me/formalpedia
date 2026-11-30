-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.defectiveRecordPairLawOfRegeneration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:23.606052+00:00
-- url     : https://prove2.me/submissions/725526e4-50c8-47d0-b6d7-3f21c8117b78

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

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Kyprianou.Ch05

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Measure ℝ) [IsProbabilityMeasure F] (r : ENNReal)
    (S J : ℕ → Ω → ℝ) (D : ℕ → Set Ω)
    (hmS : ∀ n, Measurable (S n)) (hmJ : ∀ n, Measurable (J n))
    (hD0 : D 0 = univ) (hS0 : S 0 =ᵐ[P] fun _ => 0)
    (hAdd : ∀ n, S (n+1) =ᵐ[P.restrict (D (n+1))]
      fun w => S n w + J n w)
    (hStep : ∀ n,
      (P.restrict (D (n+1))).map (fun w => (S n w, J n w)) =
      (r • (P.restrict (D n)).map (S n)).prod F) :
    (∀ n, (P.restrict (D n)).map (S n) = r^n • renewalConvolutionPower F n) ∧
    (∀ n, (P.restrict (D (n+1))).map (fun w => (S n w, J n w)) =
      (r^(n+1) • renewalConvolutionPower F n).prod F) := by
  have hBase : (P.restrict (D 0)).map (S 0) = r^0 • renewalConvolutionPower F 0 := by
    rw [hD0, Measure.restrict_univ, Measure.map_congr hS0]
    simp [renewalConvolutionPower]
  have hMarginal (n : ℕ) : (P.restrict (D n)).map (S n) =
      r^n • renewalConvolutionPower F n := by
    induction n with
    | zero => exact hBase
    | succ n ih =>
      rw [Measure.map_congr (hAdd n)]
      let addPair : ℝ × ℝ → ℝ := fun p => p.1 + p.2
      have hM : Measurable addPair := measurable_fst.add measurable_snd
      have hP : Measurable (fun w => (S n w, J n w)) := (hmS n).prodMk (hmJ n)
      change (P.restrict (D (n+1))).map
        (addPair ∘ fun w => (S n w, J n w)) = _
      rw [← Measure.map_map hM hP, hStep n, ih, smul_smul, ← pow_succ']
      change ((r^(n+1) • renewalConvolutionPower F n).prod F).map addPair =
        r^(n+1) • (renewalConvolutionPower F n).conv F
      rw [Measure.prod_smul_left, Measure.map_smul]
      rfl
  refine ⟨hMarginal, ?_⟩
  intro n
  rw [hStep n, hMarginal n, smul_smul, ← pow_succ']
