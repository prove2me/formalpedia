-- Prove2me | solution 1 for QDeformedDiscreteRicci.grassmann_excess_hw_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:10:37.013334+00:00
-- url     : https://prove2.me/submissions/b0482da6-3474-4f86-afb6-23cd5de85311

import Theorems.hex_e4.hex_9f.Thm_QDeformedDiscreteRicci_int_mul_pos

open QDeformedDiscreteRicci

theorem solution (q K M : Int) (hq : 1 ≤ q) (hK : 2 ≤ K) (hM : 2 ≤ M) :
    0 < q * (K * M * (q * q + 2 * q - 1) + 2 * K * (q + 1) + 2 * M * (q + 1)) := by
  have hq2 : 1 ≤ q * q := int_mul_pos (by omega) (by omega)
  have t1 : 0 < K * M * (q * q + 2 * q - 1) := int_mul_pos (int_mul_pos (by omega) (by omega)) (by omega)
  have t2 : 0 < 2 * K * (q + 1) := int_mul_pos (by omega) (by omega)
  have t3 : 0 < 2 * M * (q + 1) := int_mul_pos (by omega) (by omega)
  exact int_mul_pos (by omega) (by omega)
