-- Prove2me | solution 1 for QuantumEpigenetics.T04_bloch_purity_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:59:39.022628+00:00
-- url     : https://prove2.me/submissions/b45bb43e-1813-4dbf-94ea-08aadbc3b034

import Theorems.hex_1e.hex_6d.Thm_QuantumEpigenetics_sq_nonneg

open QuantumEpigenetics

theorem solution (x y z : Int) :
    1 ≤ 1 + (x * x + y * y + z * z) := by
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  have hz := sq_nonneg z
  omega
