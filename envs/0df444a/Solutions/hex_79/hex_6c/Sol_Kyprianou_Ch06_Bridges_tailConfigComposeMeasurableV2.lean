-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailConfigComposeMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:18:14.952826+00:00
-- url     : https://prove2.me/submissions/0117b91b-e1ab-4520-ad8f-4f9efe30176f

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_e9.hex_d7.Thm_Kyprianou_Ch06_Bridges_tailShiftedRestrictMapMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) (hConfig : Measurable config)
    (s : NNReal) :
    Measurable (fun w : Omega => ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) := by
  exact (Kyprianou.Ch06.Bridges.tailShiftedRestrictMapMeasurableV2 s).comp hConfig
