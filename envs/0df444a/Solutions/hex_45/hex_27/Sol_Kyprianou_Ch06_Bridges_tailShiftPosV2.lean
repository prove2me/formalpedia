-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftPosV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:25:31.979853+00:00
-- url     : https://prove2.me/submissions/aa4ab934-25b0-4745-8868-e52c209d0ca5

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
set_option autoImplicit false
open scoped NNReal
open Kyprianou.Ch06
theorem solution (s : NNReal) (a : NNReal × Kyprianou.Ch06.ExcursionMarkV2) (h : s < a.1) : 0 < a.1 - s := by
  exact tsub_pos_of_lt h
