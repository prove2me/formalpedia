-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.withTopAddCoeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:17.728647+00:00
-- url     : https://prove2.me/submissions/f5c8c891-a871-4e7d-abb8-31c4a41fdd16

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution
    (a b : NNReal) :
    ((a + b : NNReal) : WithTop NNReal) = (a : WithTop NNReal) + (b : WithTop NNReal) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
