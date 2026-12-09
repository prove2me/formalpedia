-- Prove2me | solution 1 for QDeformedDiscreteRicci.grassmann_excess_f_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:10:25.614279+00:00
-- url     : https://prove2.me/submissions/52670d0e-476f-4afa-81e2-750578c2cd06

import Theorems.hex_e4.hex_9f.Thm_QDeformedDiscreteRicci_int_mul_pos

open QDeformedDiscreteRicci

theorem solution (q K M : Int) (hq : 1 ≤ q) (hK : 2 ≤ K) (hM : 2 ≤ M) :
    0 < q * (K * M * (q * q + 2 * q - 1) + 2 * K + 2 * M - 2) := by
  have hq2 : 1 ≤ q * q := int_mul_pos (by omega) (by omega)
  have hKM : 0 < K * M := int_mul_pos (by omega) (by omega)
  have hterm : 0 < K * M * (q * q + 2 * q - 1) := int_mul_pos hKM (by omega)
  exact int_mul_pos (by omega) (by omega)
