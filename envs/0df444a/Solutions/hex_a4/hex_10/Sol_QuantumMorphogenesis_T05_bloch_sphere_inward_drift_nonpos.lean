-- Prove2me | solution 1 for QuantumMorphogenesis.T05_bloch_sphere_inward_drift_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:18:43.49833+00:00
-- url     : https://prove2.me/submissions/c52efa66-deed-4bc7-af78-09dd8b7edc79

import Theorems.hex_33.hex_cb.Thm_QuantumMorphogenesis_mul_nonneg_int
import Theorems.hex_08.hex_24.Thm_QuantumMorphogenesis_sq_nonneg_int

open QuantumMorphogenesis

theorem solution (z z0 gp gz : Int)
    (hgp : 0 ≤ gp) (hgz : 0 ≤ gz) (hz : z * z ≤ 1) (hz0 : z0 * z0 ≤ 1) :
    -(2 * gp * (1 - z * z)) - gz * ((z - z0) * (z - z0) + (1 - z0 * z0)) ≤ 0 := by
  have p1 : 0 ≤ 2 * gp * (1 - z * z) := mul_nonneg_int (by omega) (by omega)
  have p2 : 0 ≤ (z - z0) * (z - z0) := sq_nonneg_int (z - z0)
  have p3 : 0 ≤ gz * ((z - z0) * (z - z0) + (1 - z0 * z0)) := mul_nonneg_int hgz (by omega)
  omega
