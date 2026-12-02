-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.occupationClockLocalTimePackage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:44:16.153613+00:00
-- url     : https://prove2.me/submissions/dcf99968-2bdf-48f7-baac-0136931219db

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_ec.hex_e4.Thm_Kyprianou_Ch06_WorkerC_adaptedContinuousOccupationClock
import Theorems.hex_d4.hex_92.Thm_Kyprianou_Ch06_WorkerC_occupationClockSupport
import Theorems.hex_cd.hex_c9.Thm_Kyprianou_Ch06_WorkerC_occupationClockRawRegeneration
import Mathlib.MeasureTheory.OuterMeasure.AE
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hNegativeIrregular : IsIrregularFor P X 0 (Set.Iio 0)) :
    ∃ A : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X A ∧
      (∀ᵐ omega ∂P, ∀ t : NNReal,
        (A t omega : Real) =
          ∫ s in Set.Icc (0 : NNReal) t,
            if X s omega = runningMaximum X s omega
            then (1 : Real)
            else 0 ∂(Measure.map Real.toNNReal
              (volume.restrict (Set.Ici (0 : Real))))) := by
  classical
  obtain ⟨A, hAadapt, hApaths, hAoccupation, hAintegral⟩ :=
    WorkerC.adaptedContinuousOccupationClock P F X L hX hL
  have hApath : ∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w) ∧
      Continuous (fun t => A t w) := by
    intro w
    rcases hApaths w with ⟨hzero, hmono, hlip⟩
    exact ⟨hzero, hmono, hlip.continuous⟩
  have hAsupport := WorkerC.occupationClockSupport
    P X hX hNegativeIrregular A hApath hAoccupation
  have hAreg := WorkerC.occupationClockRawRegeneration
    P F X L A hX hL.2.2.2.2
    (fun w => ⟨(hApaths w).1, (hApaths w).2.1⟩) hAoccupation
  have hAlocal : IsContinuousLocalTimeAtMaximum P F X A := by
    refine ⟨hL.1, hAadapt, ?_, ?_, hAreg⟩
    · filter_upwards [hAsupport.1] with w hs
      rcases hApaths w with ⟨hzero, hmono, hlip⟩
      exact ⟨hlip.continuous, hmono, hzero, hs⟩
    · refine ⟨1, ?_⟩
      have hpositive : ∀ᵐ w ∂P, 0 < A 1 w := by
        filter_upwards [hAsupport.2] with w hw
        exact hw 1 (by norm_num)
      have hnonzero : {w | A 1 w ≠ 0} =ᵐ[P] Set.univ := by
        filter_upwards [hpositive] with w hw
        change (A 1 w ≠ 0) = True
        exact propext ⟨fun _ => trivial, fun _ => ne_of_gt hw⟩
      have hmeasure : P {w | A 1 w ≠ 0} = 1 := by
        calc
          P {w | A 1 w ≠ 0} = P Set.univ := MeasureTheory.measure_congr hnonzero
          _ = 1 := measure_univ
      simpa [hmeasure]
  exact ⟨A, hAlocal, hAintegral⟩
