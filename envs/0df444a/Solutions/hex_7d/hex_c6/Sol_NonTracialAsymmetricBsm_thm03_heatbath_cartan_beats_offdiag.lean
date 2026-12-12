-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm03_heatbath_cartan_beats_offdiag
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:18:46.185176+00:00
-- url     : https://prove2.me/submissions/a1293436-6aa4-4f65-8038-7ff190c5698e

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_a2.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_nonneg
import Theorems.hex_2b.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_pos
import Theorems.hex_53.hex_e4.Thm_NonTracialAsymmetricBsm_int_sq_nonneg

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (N D p : Int)
    (hN : 3 ≤ N) (hD : 0 < D) (hmax : D ≤ N * p) :
    N * D < N * (p * ((N - 1) * (N - 1))) := by
  have hsq : N < (N - 1) * (N - 1) := by
    have hm : 0 ≤ N - 3 := by omega
    have hEq : (N - 1) * (N - 1) - N = (N - 3) * (N - 3) + 3 * (N - 3) + 1 := by grind
    have h1 : 0 ≤ (N - 3) * (N - 3) := int_sq_nonneg (N - 3)
    omega
  have h1 : 0 < D * ((N - 1) * (N - 1) - N) := int_mul_pos hD (by omega)
  have h1' : D * N < D * ((N - 1) * (N - 1)) := by grind
  have h2 : D * ((N - 1) * (N - 1)) ≤ (N * p) * ((N - 1) * (N - 1)) := by
    have hnn : 0 ≤ (N - 1) * (N - 1) := int_sq_nonneg (N - 1)
    have h3 : 0 ≤ (N * p - D) * ((N - 1) * (N - 1)) := int_mul_nonneg (by omega) hnn
    grind
  grind
