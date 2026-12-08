-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.withTopUntopDCoeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:43.067746+00:00
-- url     : https://prove2.me/submissions/116e7aad-b6a9-446d-9d31-173c6b49d499

import Mathlib
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : ((a : WithTop NNReal).untopD 0 = a) := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
