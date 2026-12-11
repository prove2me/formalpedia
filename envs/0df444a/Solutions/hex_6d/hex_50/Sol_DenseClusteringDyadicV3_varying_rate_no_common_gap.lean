-- Prove2me | solution 1 for DenseClusteringDyadicV3.varying_rate_no_common_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:51:12.128863+00:00
-- url     : https://prove2.me/submissions/10e51226-91e1-4b3a-9122-eafdbeed200e

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution (p q : Int) (hp : 0 ≤ p) (hpq : p < q) :
    let j : Int := q
    (j + 1 < j + 2) ∧ (p * (j + 2) < q * (j + 1)) := by
  constructor
  · omega
  · have h1 : q + 1 ≤ (q - p) * (q + 1) := by
      have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ q - p) (by omega : 0 ≤ q + 1)
      omega
    have hdiff : q * (q + 1) - p * (q + 2) = (q - p) * (q + 1) - p := by grind
    omega
