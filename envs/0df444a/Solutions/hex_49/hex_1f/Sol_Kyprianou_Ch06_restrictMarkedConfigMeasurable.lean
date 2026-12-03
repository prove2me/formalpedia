-- Prove2me | solution 1 for Kyprianou.Ch06.restrictMarkedConfigMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @Cloud 
-- created : 2026-12-03T02:46:58.904163+00:00
-- url     : https://prove2.me/submissions/1fbd579f-caed-4110-8914-9f315435ff9a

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
    (G : MeasurableSpace Omega)
    (mu : Omega → Measure (NNReal × ExcursionMarkV2))
    (hmu : @Measurable Omega (Measure (NNReal × ExcursionMarkV2)) G inferInstance mu)
    (s : NNReal) :
    @Measurable Omega (Measure (NNReal × ExcursionMarkV2)) G inferInstance
      (fun w => (mu w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by
  have hS : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} :=
    measurable_fst measurableSet_Iic
  refine Measure.measurable_of_measurable_coe (mβ := G) _ fun t ht => ?_
  simp only [Measure.restrict_apply ht]
  exact (Measure.measurable_coe (ht.inter hS)).comp hmu
