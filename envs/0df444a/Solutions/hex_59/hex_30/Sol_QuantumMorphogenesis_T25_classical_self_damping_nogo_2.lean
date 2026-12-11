-- Prove2me | solution 2 for QuantumMorphogenesis.T25_classical_self_damping_nogo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:24:00.452869+00:00
-- url     : https://prove2.me/submissions/c6607e4e-8ada-41bb-ae86-36d990ae827d

import Theorems.hex_33.hex_cb.Thm_QuantumMorphogenesis_mul_nonneg_int
import Theorems.hex_b5.hex_1b.Thm_QuantumMorphogenesis_mul_pos_int
import Theorems.hex_08.hex_24.Thm_QuantumMorphogenesis_sq_nonneg_int

open QuantumMorphogenesis

theorem solution (g1 g2 a b D1 D2 k2 : Int)
    (hg1 : 0 < g1) (hg2 : 0 < g2) (hdet : 0 < g1 * g2 - a * b)
    (hD1 : 0 < D1) (hD2 : 0 < D2) (hk : 0 ≤ k2) :
    0 < (g1 * g2 - a * b) + (D1 * g2 + D2 * g1) * k2 + (D1 * D2) * (k2 * k2) := by
  have p1 : 0 < D1 * g2 := mul_pos_int hD1 hg2
  have p2 : 0 < D2 * g1 := mul_pos_int hD2 hg1
  have p3 : 0 ≤ (D1 * g2 + D2 * g1) * k2 := mul_nonneg_int (by omega) hk
  have p4 : 0 ≤ (D1 * D2) * (k2 * k2) := mul_nonneg_int (mul_nonneg_int (by omega) (by omega)) (sq_nonneg_int k2)
  omega
