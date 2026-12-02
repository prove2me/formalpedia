-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftZeroMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:07:40.430878+00:00
-- url     : https://prove2.me/submissions/886854fa-b60c-49c5-a29f-472482aa2fcb

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (a : NNReal × ExcursionMarkV2) :
    (a.1 - 0, a.2) = a := by
  simp [tsub_zero]
