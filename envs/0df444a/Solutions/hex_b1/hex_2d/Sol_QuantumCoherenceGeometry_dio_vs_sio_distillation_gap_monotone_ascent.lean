-- Prove2me | solution 1 for QuantumCoherenceGeometry.dio_vs_sio_distillation_gap_monotone_ascent
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:26:52.696828+00:00
-- url     : https://prove2.me/submissions/0d1a038c-de91-493a-95cd-1b3f758f5bd7

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (d1 d2 Z g1 g2 : Int)
    (hd1 : 4 ≤ d1) (hlt : d1 < d2)
    (hp1 : 0 < Z - 2 * g1) (hp2 : 0 < Z - 2 * g2)
    (heq1 : (Z - 2 * g1) * (Z - 2 * g1) * (d1 - 1) = Z * Z)
    (heq2 : (Z - 2 * g2) * (Z - 2 * g2) * (d2 - 1) = Z * Z) :
    g1 < g2 := by
  by_cases h : g1 < g2
  · exact h
  · have hle : Z - 2 * g1 ≤ Z - 2 * g2 := by omega
    have hsq_le : (Z - 2 * g1) * (Z - 2 * g1) ≤ (Z - 2 * g2) * (Z - 2 * g2) := by
      have hdiff : (Z - 2 * g2) * (Z - 2 * g2) - (Z - 2 * g1) * (Z - 2 * g1)
          = ((Z - 2 * g2) - (Z - 2 * g1)) * ((Z - 2 * g2) + (Z - 2 * g1)) := by grind
      have hnn : 0 ≤ ((Z - 2 * g2) - (Z - 2 * g1)) * ((Z - 2 * g2) + (Z - 2 * g1)) :=
        Int.mul_nonneg (by omega) (by omega)
      omega
    have hpos2 : 0 < (Z - 2 * g2) * (Z - 2 * g2) := mul_pos_int hp2 hp2
    have hstrict : (Z - 2 * g1) * (Z - 2 * g1) * (d1 - 1)
        < (Z - 2 * g2) * (Z - 2 * g2) * (d2 - 1) := by
      have h1 : 0 ≤ ((Z - 2 * g2) * (Z - 2 * g2) - (Z - 2 * g1) * (Z - 2 * g1)) * (d1 - 1) :=
        Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 < (Z - 2 * g2) * (Z - 2 * g2) * (d2 - d1) := mul_pos_int hpos2 (by omega)
      have hrew : (Z - 2 * g2) * (Z - 2 * g2) * (d2 - 1)
          - (Z - 2 * g1) * (Z - 2 * g1) * (d1 - 1)
          = ((Z - 2 * g2) * (Z - 2 * g2) - (Z - 2 * g1) * (Z - 2 * g1)) * (d1 - 1)
            + (Z - 2 * g2) * (Z - 2 * g2) * (d2 - d1) := by grind
      omega
    omega
