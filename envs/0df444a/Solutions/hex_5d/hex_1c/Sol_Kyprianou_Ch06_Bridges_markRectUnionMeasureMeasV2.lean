-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectUnionMeasureMeasV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:40:14.782788+00:00
-- url     : https://prove2.me/submissions/3b7854c3-4405-4d16-84c4-69db3849e104

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (A B : Set (NNReal × ExcursionMarkV2))
    (hd : Disjoint A B) (hm : MeasurableSet B) :
    mu (A ∪ B) = mu A + mu B := by
  exact MeasureTheory.measure_union hd hm
