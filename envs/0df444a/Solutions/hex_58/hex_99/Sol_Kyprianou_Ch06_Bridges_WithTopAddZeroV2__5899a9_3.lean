-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.WithTopAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:07.090263+00:00
-- url     : https://prove2.me/submissions/e2ec5034-9d76-4bca-9ba0-068563f82e0e

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false
theorem solution
    (a : WithTop NNReal) : a + 0 = a := by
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
