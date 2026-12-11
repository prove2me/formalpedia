-- Prove2me | solution 2 for QuantumEpigenetics.T20_transverse_decay_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:04:02.905082+00:00
-- url     : https://prove2.me/submissions/7d3cd7db-e8d4-47fd-b047-668bbc950e79

import Theorems.hex_1e.hex_6d.Thm_QuantumEpigenetics_sq_nonneg

open QuantumEpigenetics

theorem solution (g x z : Int) (hg : 0 ≤ g) :
    -(2 * g * (x * x) * (z * z)) ≤ 0 := by
  have h1 : 0 ≤ 2 * g * (x * x) * (z * z) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg x)) (sq_nonneg z)
  omega
