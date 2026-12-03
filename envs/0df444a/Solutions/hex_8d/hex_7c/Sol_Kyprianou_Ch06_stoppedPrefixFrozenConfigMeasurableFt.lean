-- Prove2me | solution 1 for Kyprianou.Ch06.stoppedPrefixFrozenConfigMeasurableFt
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Cloud 
-- created : 2026-12-03T02:54:54.318153+00:00
-- url     : https://prove2.me/submissions/97c61bae-dce5-449c-bbf8-bee5d39d3815
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_32.hex_1c.Thm_Kyprianou_Ch06_stoppedPrefixFrozenConfigEvalMeasurableFt
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (t : NNReal) :
    @Measurable Omega (Measure (NNReal × ExcursionMarkV2)) (F t) inferInstance
      (fun w => preterminalExcursionConfigurationV2
        (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w) := by
  refine Measure.measurable_of_measurable_coe (mβ := F t) _ fun S hS => ?_
  exact Kyprianou.Ch06.stoppedPrefixFrozenConfigEvalMeasurableFt
    P X F L hX hLocal hComplete hAdapted hMarked t S hS
