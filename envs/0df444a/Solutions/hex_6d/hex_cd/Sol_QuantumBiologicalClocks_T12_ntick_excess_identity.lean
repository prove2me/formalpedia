-- Prove2me | solution 1 for QuantumBiologicalClocks.T12_ntick_excess_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:15:12.635697+00:00
-- url     : https://prove2.me/submissions/b04d6b50-ee48-47a7-aa16-fc08218ada09

import Theorems.hex_d1.hex_e1.Thm_QuantumBiologicalClocks_mul_add_sq

open QuantumBiologicalClocks

theorem solution (a y : Int) :
    (1 + a + y) * (1 + a + y) - ((1 + a) * (1 + a) - (1 - a) * y + y * y) = (3 + a) * y := by
  rw [mul_add_sq (1 + a) y]
  have h1 : 2 * (1 + a) * y = (2 + 2 * a) * y := by
    have : 2 * (1 + a) = 2 + 2 * a := by omega
    rw [this]
  have h2 : (2 + 2 * a) * y + (1 - a) * y = (3 + a) * y := by
    rw [← Int.add_mul]
    have : (2 + 2 * a) + (1 - a) = 3 + a := by omega
    rw [this]
  omega
