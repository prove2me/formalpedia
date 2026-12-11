-- Prove2me | solution 1 for QuantumSynapticPlasticity.T21_no_hopf_det_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:51:29.465216+00:00
-- url     : https://prove2.me/submissions/28f599ea-9226-405c-9247-eef3ac464672

import Theorems.hex_98.hex_1c.Thm_QuantumSynapticPlasticity_mul_nonneg_int
import Theorems.hex_cb.hex_e9.Thm_QuantumSynapticPlasticity_mul_pos_int
import Theorems.hex_55.hex_f9.Thm_QuantumSynapticPlasticity_sq_nonneg
import Theorems.hex_60.hex_6b.Thm_QuantumSynapticPlasticity_sq_pos_of_ne_zero

open QuantumSynapticPlasticity

theorem solution (a z gp w : Int) (ha : 0 < a) (hz : 0 < z) (hgp : 0 < gp) :
    0 < 2 * a * z * ((a * z + gp) * (a * z + gp)) + (w * w) * gp := by
  have h1 : 0 < 2 * a * z := mul_pos_int (by omega) hz
  have h2 : 0 < (a * z + gp) * (a * z + gp) := sq_pos_of_ne_zero (a * z + gp) (by
    have haz : 0 < a * z := mul_pos_int ha hz; omega)
  have h3 : 0 < 2 * a * z * ((a * z + gp) * (a * z + gp)) := mul_pos_int h1 h2
  have h4 : 0 ≤ (w * w) * gp := mul_nonneg_int (sq_nonneg w) (by omega)
  omega
