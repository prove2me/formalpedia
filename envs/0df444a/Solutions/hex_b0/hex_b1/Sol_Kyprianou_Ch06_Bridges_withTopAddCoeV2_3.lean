-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.withTopAddCoeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:22.286659+00:00
-- url     : https://prove2.me/submissions/0c3e44a0-c9ba-47e4-a2cc-5fe6a7421972

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution
    (a b : NNReal) :
    ((a + b : NNReal) : WithTop NNReal) = (a : WithTop NNReal) + (b : WithTop NNReal) := by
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
