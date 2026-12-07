-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.survivalExpZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:37.998501+00:00
-- url     : https://prove2.me/submissions/a9dd1527-1c8f-4a8b-a83b-fe8a38f8a5e1

import Mathlib
set_option autoImplicit false
theorem solution
    (q : Real) : Real.exp (-q * 0) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
