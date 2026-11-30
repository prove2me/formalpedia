-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.candidateLaplaceAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:06:06.296724+00:00
-- url     : https://prove2.me/submissions/61e9d35e-a971-4c6a-8645-88a0dafc8205

import Mathlib
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false


/-- Substitute the two exponent identities and clear positive denominators. -/
theorem solution (eta d alpha beta c J K phi : ℝ)
    (he : 0 < eta) (ha : 0 < alpha) (hb : 0 ≤ beta)
    (hc : c = eta-d*alpha-J) (hp : phi = eta+d*beta+K) :
    alpha*(c+J+K)/(eta*(alpha+beta)) =
      alpha*phi/(eta*(alpha+beta)) - d*alpha/eta := by
  have hab : 0 < alpha+beta := by linarith
  rw [hc, hp]
  field_simp [ne_of_gt he, ne_of_gt hab] <;> ring

