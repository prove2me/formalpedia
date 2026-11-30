-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.candidateMassAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:06:05.222542+00:00
-- url     : https://prove2.me/submissions/71f45645-1fc1-4530-80e6-f516a382a9c3

import Mathlib
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false


/-- Substitute the extended exponent identity and simplify. -/
theorem solution (eta d alpha c J : ℝ)
    (he : 0 < eta) (hc : c = eta-d*alpha-J) :
    d*alpha/eta + (c+J)/eta = 1 := by
  rw [hc]
  field_simp [ne_of_gt he] <;> ring

