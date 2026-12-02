-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorConfigRestrictMeasurableCompV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:07:44.760014+00:00
-- url     : https://prove2.me/submissions/cbe54530-80ca-4f6d-8555-d30e0febdc69

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution (O : Type) [MeasurableSpace O]
    (cfg : O → Measure (NNReal × Kyprianou.Ch06.ExcursionMarkV2))
    (hcfg : Measurable cfg) (s : NNReal) :
    Measurable (fun w : O => (cfg w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s}) := by
  have hS : MeasurableSet {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} := by
    have h1 : MeasurableSet (Set.Iic s : Set NNReal) := measurableSet_Iic
    have hEq : {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} = (Set.Iic s) ×ˢ (Set.univ : Set Kyprianou.Ch06.ExcursionMarkV2) := by
      ext a
      simp
    rw [hEq]
    exact h1.prod MeasurableSet.univ
  apply MeasureTheory.Measure.measurable_of_measurable_coe
  intro t ht
  have hInter : MeasurableSet (t ∩ {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s}) := ht.inter hS
  have hEq2 : ∀ w : O, ((cfg w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s}) t = cfg w (t ∩ {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s}) := by
    intro w
    exact Measure.restrict_apply ht
  simp_rw [hEq2]
  exact (MeasureTheory.Measure.measurable_coe hInter).comp hcfg
