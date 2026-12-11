-- Prove2me | solution 1 for QuantumSynapticPlasticity.T23_cubic_strictly_concave
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:52:02.918411+00:00
-- url     : https://prove2.me/submissions/2b8ae43a-253c-42ff-8d4d-75c250601bda

import Theorems.hex_98.hex_1c.Thm_QuantumSynapticPlasticity_mul_nonneg_int
import Theorems.hex_cb.hex_e9.Thm_QuantumSynapticPlasticity_mul_pos_int
import Theorems.hex_55.hex_f9.Thm_QuantumSynapticPlasticity_sq_nonneg

open QuantumSynapticPlasticity

theorem solution (a gp z : Int) (ha : 0 < a) (hgp : 0 < gp) (hz : 0 ≤ z) :
    (-6) * (a * a) * z - 2 * a * gp < 0 := by
  have h1 : 0 ≤ 6 * (a * a) * z := mul_nonneg_int (mul_nonneg_int (by omega) (sq_nonneg a)) hz
  have h2 : 0 < 2 * a * gp := mul_pos_int (by omega) hgp
  have h3 : (-6) * (a * a) * z = -(6 * (a * a) * z) := by rw [Int.neg_mul, Int.neg_mul]
  omega
