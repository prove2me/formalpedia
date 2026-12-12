-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm06_heatbath_lower_bound_and_half_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:19:35.910406+00:00
-- url     : https://prove2.me/submissions/0f89c584-5340-410d-a81e-b22723918360

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_a2.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_nonneg
import Theorems.hex_2b.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_pos

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (D p DS : Int)
    (hD : 0 < D) (hp : p < D) (hDS : 0 < DS) :
    0 < (D - p) * DS + 2 * D ∧
    (2 * p ≤ D → 0 < (D - 2 * p) * DS + 4 * D) := by
  constructor
  · have h1 : 0 < (D - p) * DS := int_mul_pos (by omega) hDS
    omega
  · intro hhalf
    have h1 : 0 ≤ (D - 2 * p) * DS := int_mul_nonneg (by omega) (by omega)
    omega
