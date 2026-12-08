-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.coeUntopDIdV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:43.285796+00:00
-- url     : https://prove2.me/submissions/3ac6a65e-508b-4980-947a-973b7e42b312

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution
    (a : NNReal) : (WithTop.untopD 0 (a : WithTop NNReal) = a) := by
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
