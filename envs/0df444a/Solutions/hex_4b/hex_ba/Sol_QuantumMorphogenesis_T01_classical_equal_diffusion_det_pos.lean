-- Prove2me | solution 1 for QuantumMorphogenesis.T01_classical_equal_diffusion_det_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:17:47.277326+00:00
-- url     : https://prove2.me/submissions/507ca5b0-f7e6-4617-9889-492b55930648

import Theorems.hex_33.hex_cb.Thm_QuantumMorphogenesis_mul_nonneg_int
import Theorems.hex_08.hex_24.Thm_QuantumMorphogenesis_sq_nonneg_int

open QuantumMorphogenesis

theorem solution (g1 g2 a b D k2 : Int)
    (htau : 0 < g1 + g2) (hdet : 0 < g1 * g2 - a * b) (hD : 0 < D) (hk : 0 ≤ k2) :
    0 < (g1 + D * k2) * (g2 + D * k2) - a * b := by
  have p1 : 0 ≤ D * (g1 + g2) * k2 := mul_nonneg_int (mul_nonneg_int (by omega) (by omega)) hk
  have p2 : 0 ≤ (D * D) * (k2 * k2) := mul_nonneg_int (sq_nonneg_int D) (sq_nonneg_int k2)
  have hid : (g1 + D * k2) * (g2 + D * k2) - a * b =
      (g1 * g2 - a * b) + D * (g1 + g2) * k2 + (D * D) * (k2 * k2) := by
    simp only [Int.add_mul, Int.mul_add]
    have h1 : g1 * (D * k2) = D * g1 * k2 := by ac_rfl
    have h2 : D * k2 * g2 = D * g2 * k2 := by ac_rfl
    have h3 : D * k2 * (D * k2) = (D * D) * (k2 * k2) := by ac_rfl
    rw [h1, h2, h3]
    omega
  omega
