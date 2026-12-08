-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.withTopCoeZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:31.157212+00:00
-- url     : https://prove2.me/submissions/8c8f2a97-918d-49e3-beed-85adf3e1c50c

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution : ((0 : NNReal) : WithTop NNReal) = 0 := by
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
