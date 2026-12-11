-- Prove2me | solution 2 for QuantumGeneRegulation.T24_universal_bursting_silencing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:08:29.319762+00:00
-- url     : https://prove2.me/submissions/48903f5d-f6a5-420e-9de9-6eb2722130a8

import Theorems.hex_60.hex_b4.Thm_QuantumGeneRegulation_mul_sq_nonneg

open QuantumGeneRegulation

theorem solution (A g d : Int) (hA : 2 ≤ A) (hg : 0 ≤ g) :
    0 < A * ((A + 2 * g) * (A + 2 * g + 2)) + (A - 2) * (d * d) := by
  have p1 : 0 < A * ((A + 2 * g) * (A + 2 * g + 2)) :=
    Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
  have p2 : 0 ≤ (A - 2) * (d * d) := mul_sq_nonneg (A - 2) d (by omega)
  omega
