-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.noncompoundRegularStrictSideV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:29:57.321766+00:00
-- url     : https://prove2.me/submissions/968338de-4f69-4b55-9b60-ca38d001e29f

import Theorems.hex_81.hex_e8.Thm_Kyprianou_Ch06_WorkerA_bothOpenNotRegularImpliesClosedRegular
import Theorems.hex_63.hex_f6.Thm_Kyprianou_Ch06_onlyCompoundPoissonHasClosedNotOpenRegularity
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- A noncompound Lévy process is regular for at least one strict half-line. -/
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) (hNonCompound : ¬ IsCompoundPoissonProcess P X) :
    IsRegularFor P X 0 (Ioi 0) ∨ IsRegularFor P X 0 (Iio 0) := by
  by_contra! h
  exact hNonCompound (onlyCompoundPoissonHasClosedNotOpenRegularity P X hX
    (WorkerA.bothOpenNotRegularImpliesClosedRegular P X hX h.1 h.2) h.1)
