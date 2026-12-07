-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.WithTopAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:35.120323+00:00
-- url     : https://prove2.me/submissions/272c45ac-6662-4d9c-a46b-531dc5903db4

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false
theorem solution
    (a : WithTop NNReal) : a + 0 = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
