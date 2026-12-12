-- Prove2me | solution 1 for CovariantQECGeometry.barnum_knill_dephasing_exact_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:56:15.043316+00:00
-- url     : https://prove2.me/submissions/27dca2b0-deb0-454f-8152-2aed9b8c4298

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (K a b p q : Int) (hK : 2 ≤ K) (hpq : p < q) :
    (a * (K - 1) + b) ^ 2 * (K - 1) + (b * K - (a * (K - 1) + b)) ^ 2
      = (a ^ 2 * (K - 1) + b ^ 2) * K * (K - 1)
    ∧ (q - p) ^ 2 * (K - 1) < (q - p) ^ 2 * (K ^ 2 - 1) := by
  constructor
  · grind
  · have hqp : 0 < (q - p) * (q - p) := Int.mul_pos (by omega) (by omega)
    have hKgap : K - 1 < K ^ 2 - 1 := by
      have : K ^ 2 - K = K * (K - 1) := by grind
      have hpos : 0 < K * (K - 1) := Int.mul_pos (by omega) (by omega)
      omega
    have hdiff : 0 < (q - p) * (q - p) * ((K ^ 2 - 1) - (K - 1)) :=
      Int.mul_pos hqp (by omega)
    grind
