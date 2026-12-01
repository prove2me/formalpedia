-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.actualTripleMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:29:44.638142+00:00
-- url     : https://prove2.me/submissions/48278d60-1202-46c9-8e87-80666ce8196e

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (term : Omega → Option ExcursionMarkV2) (hTerm : Measurable term)
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) (hConfig : Measurable config) :
    Measurable (fun w : Omega => (life w, term w, config w)) := by
  exact hLife.prodMk (hTerm.prodMk hConfig)
