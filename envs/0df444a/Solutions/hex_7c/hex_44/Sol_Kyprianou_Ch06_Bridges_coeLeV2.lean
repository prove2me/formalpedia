-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.coeLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:45:52.513605+00:00
-- url     : https://prove2.me/submissions/6cf42d4a-1bbf-4942-9d2b-ddec2150614a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (s t : NNReal) (h : s ≤ t) : (s : WithTop NNReal) ≤ (t : WithTop NNReal) := by
  exact WithTop.coe_le_coe.mpr h
