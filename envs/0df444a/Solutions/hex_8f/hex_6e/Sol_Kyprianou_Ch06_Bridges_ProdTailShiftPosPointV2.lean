-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdTailShiftPosPointV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:44:12.381195+00:00
-- url     : https://prove2.me/submissions/f1eb2e25-9d0e-4afd-b1b9-ea2962dd19e3

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) (a : NNReal × E) (h : s < a.1) :
    0 < a.1 - s := by
  exact tsub_pos_of_lt h
