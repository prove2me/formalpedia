-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T01_classical_3state_sos_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:56:57.697239+00:00
-- url     : https://prove2.me/submissions/9a329b03-081d-4d0e-84fd-b9a262f69e72

import Mathlib.Tactic
theorem solution (s kp : Int) :
    let u := s * kp
    2 * ((u + s + kp) * (u + s + kp)) - 6 * (u * (s + kp + 1)) =
    (u - s) * (u - s) + (u - kp) * (u - kp) + (s - kp) * (s - kp) := by
  intro u; simp only [u]; ring
