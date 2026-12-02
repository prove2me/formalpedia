-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.irregularEntrancePositiveGap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T21:43:06.518363+00:00
-- url     : https://prove2.me/submissions/3f9bf2b8-7e29-4084-aaff-76e7ae17c865

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0)) :
    (∀ᵐ omega ∂P, 0 < firstEntranceTime X 0 (Set.Ici 0) omega) := by
  unfold IsIrregularFor at hirreg
  have hne : ∀ᵐ omega ∂P, firstEntranceTime X 0 (Set.Ici 0) omega ≠ 0 := by
    have hprime : P {omega | ¬ firstEntranceTime X 0 (Set.Ici 0) omega ≠ 0} = 0 := by
      simpa using hirreg
    exact ae_iff.mpr hprime
  filter_upwards [hne] with omega hne
  exact pos_of_ne_zero hne
