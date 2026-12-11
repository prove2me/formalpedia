-- Prove2me | solution 1 for HadamardRenyiCore.mobius_determinant_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:27:12.674401+00:00
-- url     : https://prove2.me/submissions/9bad69c2-ee2e-4cad-80e9-e6dfeb2e2388

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s p q : Int) (hs : 1 < s) (hq : 0 < q)
    (hlo : q < s * p) (hhi : 2 * (s * p) ≤ (s + 1) * q) :
    -(((s * p - q) * (s * p - q)) * ((s * s) * (q * q) - 2 * ((s * p) * q) + q * q)) < 0 := by
  have h1 : 0 < s * p - q := by linarith
  have h2 : 0 < (s * s) * (q * q) - 2 * ((s * p) * q) + q * q := by
    have : 0 < q * q := by positivity
    have hq2 : 2 * (s * p) * q ≤ (s + 1) * q * q := by nlinarith
    nlinarith [mul_pos this (show 0 < s * s - s by nlinarith)]
  have := mul_pos (mul_pos h1 h1) h2
  linarith
