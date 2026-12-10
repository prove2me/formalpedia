-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.gram_exponent_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T12:40:29.366805+00:00
-- url     : https://prove2.me/submissions/ab33349b-9d24-488e-b14c-8721760c227f

import Mathlib

theorem solution (VC VP VN VU M0 T n1 nn Dno Dn q1 q2 q3 c2 : ℝ) (h1 : q3 ≤ q2 + VP / 2) (h2 : q2 + c2 = q1)
    (h3 : c2 = VU / 2) (h4 : q1 ≤ VN / 2) (h5 : M0 = VC + VP + VN) (h6 : M0 ≤ T)
    (h7 : Dno + (n1 - VP) / 2 + (nn - VN) / 2 ≤ Dn) :
    VC + (nn / 2 + Dno - VU / 2) + VU + q3 ≤ T - n1 / 2 + Dn := by
  linarith
