-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftAddCommV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:08.368684+00:00
-- url     : https://prove2.me/submissions/9ff5c4d7-f135-4107-a4d1-e61edfd4f392

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s t : NNReal) : s + t = t + s := by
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
