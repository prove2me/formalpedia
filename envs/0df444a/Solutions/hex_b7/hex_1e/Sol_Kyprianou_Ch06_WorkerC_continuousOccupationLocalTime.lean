-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousOccupationLocalTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:36:19.546407+00:00
-- url     : https://prove2.me/submissions/d26da324-ef0a-48d3-979a-6a92285ca69c

import Theorems.hex_ec.hex_e4.Thm_Kyprianou_Ch06_WorkerC_adaptedContinuousOccupationClock
import Theorems.hex_d4.hex_92.Thm_Kyprianou_Ch06_WorkerC_occupationClockSupport
import Theorems.hex_cd.hex_c9.Thm_Kyprianou_Ch06_WorkerC_occupationClockRawRegeneration
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false
/-- Maximum occupation is a continuous local time in the raw filtration. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hirr : IsIrregularFor P X 0 (Iio 0)) :
    ∃ A : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X A ∧
      (∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w) ∧ LipschitzWith 1 (fun t => A t w)) ∧
      ∀ᵐ w ∂P, ∀ t, (A t w : Real) =
        ∫ s in Icc 0 t, if X s w = runningMaximum X s w then (1 : Real) else 0
          ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))) := by
  classical
  obtain ⟨A, had, hp, hocc, hint⟩ :=
    WorkerC.adaptedContinuousOccupationClock P F X L hX hL
  obtain ⟨hs, hpos⟩ := WorkerC.occupationClockSupport P X hX hirr A
    (fun w => ⟨(hp w).1, (hp w).2.1, (hp w).2.2.continuous⟩) hocc
  have hreg := WorkerC.occupationClockRawRegeneration P F X L A hX
    hL.2.2.2.2 (fun w => ⟨(hp w).1, (hp w).2.1⟩) hocc
  refine ⟨A, ⟨hL.1, had, ?_, ?_, hreg⟩, hp, hint⟩
  · filter_upwards [hs] with w hw
    exact ⟨(hp w).2.2.continuous, (hp w).2.1, (hp w).1, hw⟩
  · refine ⟨1, ?_⟩
    have hfull : ∀ᵐ w ∂P, A 1 w ≠ 0 := hpos.mono (fun w hw => ne_of_gt (hw 1 zero_lt_one))
    have he : P {w | A 1 w ≠ 0} = 1 := by
      rw [← measure_univ (μ := P)]
      exact measure_congr (by filter_upwards [hfull] with w hw; exact propext ⟨fun _ => Set.mem_univ w, fun _ => hw⟩)
    rw [he]
    exact zero_lt_one
