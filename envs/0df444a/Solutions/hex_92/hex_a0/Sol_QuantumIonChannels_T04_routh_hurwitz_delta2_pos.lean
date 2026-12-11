-- Prove2me | solution 1 for QuantumIonChannels.T04_routh_hurwitz_delta2_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:15:13.860268+00:00
-- url     : https://prove2.me/submissions/51e40ede-a9a2-4f4b-8e1e-1c89450a68f1

import Theorems.hex_5a.hex_be.Thm_QuantumIonChannels_sq_nonneg

open QuantumIonChannels

theorem solution (A y V : Int) (hA : A ≥ 1) (hy : y ≥ 1) :
    A * (A * A + V * V) + 4 * A * (A + 1) + y * (A + 2) ≥ 12 := by
  have hAA : A * A ≥ 1 := by
    have := Int.mul_le_mul hA hA (by decide : (0 : Int) ≤ 1) (by omega)
    omega
  have hVV : V * V ≥ 0 := sq_nonneg V
  have h1 : A * (A * A + V * V) ≥ 1 := by
    have hsum : A * A + V * V ≥ 1 := by omega
    have := Int.mul_le_mul hA hsum (by decide : (0 : Int) ≤ 1) (by omega)
    omega
  have h2 : 4 * A * (A + 1) ≥ 8 := by
    have hA1 : A + 1 ≥ 2 := by omega
    have h4A : 4 * A ≥ 4 := by omega
    have := Int.mul_le_mul h4A hA1 (by decide : (0 : Int) ≤ 2) (by omega)
    omega
  have h3 : y * (A + 2) ≥ 3 := by
    have hA2 : A + 2 ≥ 3 := by omega
    have := Int.mul_le_mul hy hA2 (by decide : (0 : Int) ≤ 3) (by omega)
    omega
  omega
