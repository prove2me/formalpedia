-- Prove2me | solution 2 for QuantumCoherenceGeometry.dio_vs_sio_distillation_gap_monotone_ascent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:27:35.747095+00:00
-- url     : https://prove2.me/submissions/f7c9adce-111b-4fb9-8a71-c8e69360b697

import Mathlib
theorem solution (d1 d2 Z g1 g2 : Int)
    (hd1 : 4 ≤ d1) (hlt : d1 < d2)
    (hp1 : 0 < Z - 2 * g1) (hp2 : 0 < Z - 2 * g2)
    (heq1 : (Z - 2 * g1) * (Z - 2 * g1) * (d1 - 1) = Z * Z)
    (heq2 : (Z - 2 * g2) * (Z - 2 * g2) * (d2 - 1) = Z * Z) :
    g1 < g2 := by
  by_contra h
  have h1 : Z - 2 * g1 ≤ Z - 2 * g2 := by omega
  have h2 : (Z - 2 * g1) * (Z - 2 * g1) ≤ (Z - 2 * g2) * (Z - 2 * g2) := by nlinarith
  have h3 : (Z - 2 * g1) * (Z - 2 * g1) * (d1 - 1) < (Z - 2 * g1) * (Z - 2 * g1) * (d2 - 1) := by
    apply mul_lt_mul_of_pos_left (by omega); positivity
  have h4 : (Z - 2 * g1) * (Z - 2 * g1) * (d2 - 1) ≤ (Z - 2 * g2) * (Z - 2 * g2) * (d2 - 1) :=
    mul_le_mul_of_nonneg_right h2 (by omega)
  omega
