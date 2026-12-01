-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.irregularNegativeOccupationClockLocalTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:01:51.530164+00:00
-- url     : https://prove2.me/submissions/fdba9300-9b25-4b25-85d1-5906e03a1f03

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_ec.hex_e4.Thm_Kyprianou_Ch06_WorkerC_adaptedContinuousOccupationClock
import Theorems.hex_d4.hex_92.Thm_Kyprianou_Ch06_WorkerC_occupationClockSupport
import Theorems.hex_cd.hex_c9.Thm_Kyprianou_Ch06_WorkerC_occupationClockRawRegeneration
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
      (∀ᵐ w ∂P, ∀ t : NNReal,
        (A t w : Real) =
          ∫ s in Set.Icc (0 : NNReal) t,
            if X s w = runningMaximum X s w then (1 : Real) else 0 ∂
              (Measure.map Real.toNNReal
                (volume.restrict (Set.Ici (0 : Real))))) := by
  classical
  obtain ⟨A, hAadapt, hApath, hAmeasure, hAintegral⟩ :=
    WorkerC.adaptedContinuousOccupationClock P F X L hX hL
  have hApathContinuous : ∀ w,
      A 0 w = 0 ∧ Monotone (fun t => A t w) ∧
        Continuous (fun t => A t w) := by
    intro w
    exact ⟨(hApath w).1, (hApath w).2.1,
      (hApath w).2.2.continuous⟩
  obtain ⟨hAsupport, hApositive⟩ :=
    WorkerC.occupationClockSupport P X hX hNegativeIrregular A
      hApathContinuous hAmeasure
  have hAregeneration : LocalTimeRegeneration P F X A :=
    WorkerC.occupationClockRawRegeneration P F X L A hX
      hL.2.2.2.2
      (fun w => ⟨(hApath w).1, (hApath w).2.1⟩)
      hAmeasure
  have hAnontrivial : ∃ t : NNReal,
      0 < P {w | A t w ≠ 0} := by
    refine ⟨1, ?_⟩
    by_contra hnot
    have hzero : P {w | A 1 w ≠ 0} = 0 :=
      le_antisymm (le_of_not_gt hnot) zero_le
    have hAzero : ∀ᵐ w ∂P, A 1 w = 0 := by
      apply ae_iff.mpr
      simpa only [not_not, Set.ofPred_mem_eq] using hzero
    have hfalse : ∀ᵐ w ∂P, False := by
      filter_upwards [hAzero, hApositive] with w hwzero hwpositive
      exact (ne_of_gt (hwpositive 1 (by norm_num))) hwzero
    have hmass : P Set.univ = 0 := by
      simpa using (ae_iff.mp hfalse)
    rw [measure_univ] at hmass
    norm_num at hmass
  refine ⟨A, ⟨hL.1, hAadapt, ?_, hAnontrivial, hAregeneration⟩,
    hAintegral⟩
  filter_upwards [hAsupport] with w hs
  have hpath := hApath w
  rcases hpath with ⟨hzero, hmono, hlip⟩
  exact ⟨hlip.continuous, hmono, hzero, hs⟩
