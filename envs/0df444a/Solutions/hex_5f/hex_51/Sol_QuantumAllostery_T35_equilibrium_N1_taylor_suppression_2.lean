-- Prove2me | solution 2 for QuantumAllostery.T35_equilibrium_N1_taylor_suppression
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:21:38.534533+00:00
-- url     : https://prove2.me/submissions/c62cdad1-cb3f-4a7d-a7fa-08eb6a38cb59

import Theorems.hex_50.hex_8a.Thm_QuantumAllostery_mul_pos_int

open QuantumAllostery

theorem solution (u : Int) (hu : 0 < u) :
    6 + u * u < 6 + 3 * (u * u) := by
  have hu2 : 0 < u * u := mul_pos_int hu hu
  omega
