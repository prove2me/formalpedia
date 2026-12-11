-- Prove2me | solution 1 for QuantumMorphogenesis.T11_chiral_sign_locking_stability
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:20:23.180143+00:00
-- url     : https://prove2.me/submissions/988c6026-4817-493d-9616-fa2bad1686d4

import Theorems.hex_33.hex_cb.Thm_QuantumMorphogenesis_mul_nonneg_int
import Theorems.hex_b5.hex_1b.Thm_QuantumMorphogenesis_mul_pos_int
import Theorems.hex_08.hex_24.Thm_QuantumMorphogenesis_sq_nonneg_int

open QuantumMorphogenesis

theorem solution (g1 g2 a b D J k2 : Int)
    (htau : 0 < g1 + g2) (hdet : 0 < g1 * g2 - a * b)
    (hD : 0 < D) (hk : 0 ≤ k2) (hwrong : J * (b - a) ≤ 0) :
    0 < (g1 * g2 - a * b) + (D * (g1 + g2) - J * (b - a)) * k2 + (D * D + J * J) * (k2 * k2) := by
  have p0 : 0 < D * (g1 + g2) := mul_pos_int hD htau
  have p1 : 0 ≤ (D * (g1 + g2) - J * (b - a)) * k2 := mul_nonneg_int (by omega) hk
  have p2 : 0 ≤ (D * D + J * J) * (k2 * k2) :=
    mul_nonneg_int (by have := sq_nonneg_int D; have := sq_nonneg_int J; omega) (sq_nonneg_int k2)
  omega
