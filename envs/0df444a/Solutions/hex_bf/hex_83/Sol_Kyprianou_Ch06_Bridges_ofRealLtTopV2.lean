-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ofRealLtTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:28:59.061465+00:00
-- url     : https://prove2.me/submissions/d21d55f9-c17d-49c2-ab90-6180cdecc4fb

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (q : Real) :
    ENNReal.ofReal q < ⊤ := by
  exact ENNReal.ofReal_lt_top
