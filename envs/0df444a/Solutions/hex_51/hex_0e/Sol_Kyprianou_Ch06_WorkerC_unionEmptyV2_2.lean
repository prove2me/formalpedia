-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.unionEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:04.799337+00:00
-- url     : https://prove2.me/submissions/55c7602e-5d12-4d24-8f32-856509976fde

import Mathlib
set_option autoImplicit false
theorem solution
    {alpha : Type} (s : Set alpha) : s ∪ ∅ = s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
