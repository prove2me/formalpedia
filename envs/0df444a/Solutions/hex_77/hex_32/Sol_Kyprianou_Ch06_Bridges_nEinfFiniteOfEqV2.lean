-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.nEinfFiniteOfEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:36:51.971171+00:00
-- url     : https://prove2.me/submissions/5a1c240f-0bb3-4c4b-9b2c-030dbf60c84b

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_bf.hex_83.Thm_Kyprianou_Ch06_Bridges_ofRealLtTopV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (n : Measure Kyprianou.Ch06.ExcursionMarkV2) (q : Real)
    (h : n {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = ⊤} = ENNReal.ofReal q) :
    n {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = ⊤} < ⊤ := by
  rw [h]
  exact Kyprianou.Ch06.Bridges.ofRealLtTopV2 q
