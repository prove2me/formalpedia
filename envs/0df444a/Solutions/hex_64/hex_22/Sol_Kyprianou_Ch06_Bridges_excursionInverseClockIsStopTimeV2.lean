-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.excursionInverseClockIsStopTimeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:31:05.129812+00:00
-- url     : https://prove2.me/submissions/7bcb1fda-9ecb-4d19-bcd7-4457684bfac3

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (s : NNReal) :
    IsStopTime F (excursionInverseClockV2 L s) := by
  have hStop : IsStopTime F (inverseLocalTime L s) :=
    (Kyprianou.Ch06.inverseLocalTimeStoppingTimesComplete P F X L hLocal hComplete s).1
  have heq : excursionInverseClockV2 L s = inverseLocalTime L s := by
    funext w
    rfl
  rw [heq]
  exact hStop
