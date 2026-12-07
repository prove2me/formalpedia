-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.occupationClockPathwiseCertificate
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T14:43:28.607196+00:00
-- url     : https://prove2.me/submissions/470a6fd8-9eba-49c5-a255-98dba3edf311

import Mathlib
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_ec.hex_e4.Thm_Kyprianou_Ch06_WorkerC_adaptedContinuousOccupationClock
import Theorems.hex_d4.hex_92.Thm_Kyprianou_Ch06_WorkerC_occupationClockSupport
import Theorems.hex_cd.hex_c9.Thm_Kyprianou_Ch06_WorkerC_occupationClockRawRegeneration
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
      (∀ t, @Measurable Omega NNReal (F t) inferInstance (A t)) ∧
      (∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w) ∧
        LipschitzWith 1 (fun t => A t w)) ∧
      (∀ᵐ w ∂P, ∀ t, (A t w : ENNReal) =
        (Measure.map Real.toNNReal
          (volume.restrict (Set.Ici (0 : Real))))
          (MaximumContactTimes X w ∩ Set.Icc 0 t)) ∧
      IsContinuousLocalTimeAtMaximum P F X A := by
  obtain ⟨A, hAmeas, hApath, hAocc, _hArepr⟩ :=
    Kyprianou.Ch06.WorkerC.adaptedContinuousOccupationClock P F X L hX hL
  have hcont : ∀ w, Continuous (fun t : NNReal => A t w) :=
    fun w => (hApath w).2.2.continuous
  have hAmonoCont : ∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w) ∧
      Continuous (fun t : NNReal => A t w) :=
    fun w => ⟨(hApath w).1, (hApath w).2.1, hcont w⟩
  have hAmono : ∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w) :=
    fun w => ⟨(hApath w).1, (hApath w).2.1⟩
  obtain ⟨hsupp, hpos⟩ :=
    Kyprianou.Ch06.WorkerC.occupationClockSupport P X hX hNegativeIrregular
      A hAmonoCont hAocc
  refine ⟨A, hAmeas, hApath, hAocc, hL.1, hAmeas, ?_, ?_, ?_⟩
  · filter_upwards [hsupp] with w hw
    exact ⟨hcont w, (hApath w).2.1, (hApath w).1, hw⟩
  · have h1 : ∀ᵐ w ∂P, A 1 w ≠ 0 := by
      filter_upwards [hpos] with w hw
      exact ne_of_gt (hw 1 zero_lt_one)
    refine ⟨1, ?_⟩
    have heq : {w : Omega | A 1 w ≠ 0} =ᵐ[P] Set.univ := by
      filter_upwards [h1] with w hw
      exact eq_true hw
    have hcast : (P {w : Omega | A 1 w ≠ 0}) = 1 := by
      rw [measure_congr heq, measure_univ]
    rw [hcast]
    exact zero_lt_one
  · exact Kyprianou.Ch06.WorkerC.occupationClockRawRegeneration P F X L A
      hX hL.2.2.2.2 hAmono hAocc
