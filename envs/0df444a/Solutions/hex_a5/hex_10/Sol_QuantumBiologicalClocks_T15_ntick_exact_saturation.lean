-- Prove2me | solution 1 for QuantumBiologicalClocks.T15_ntick_exact_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:16:02.663477+00:00
-- url     : https://prove2.me/submissions/0492df9b-6994-4faa-bcfc-05a243968920

import Theorems.hex_57.hex_ee.Thm_QuantumBiologicalClocks_T13_amgm_exact_equality_deficit

open QuantumBiologicalClocks

theorem solution (a : Int) :
    (1 + 3 * a) * ((1 + a + (1 + a)) * (1 + a + (1 + a)))
      = 4 * (1 + a) * ((1 + a + (1 + a)) * (1 + a + (1 + a)) - (3 + a) * (1 + a)) := by
  have h1 : 4 * (1 + a) * ((1 + a + (1 + a)) * (1 + a + (1 + a)) - (3 + a) * (1 + a))
      - (1 + 3 * a) * ((1 + a + (1 + a)) * (1 + a + (1 + a)))
      = (3 + a) * ((1 + a + (1 + a)) * (1 + a + (1 + a)) - 4 * (1 + a) * (1 + a)) := by
    rw [Int.mul_sub, Int.mul_sub]
    have c1 : 4 * (1 + a) * ((1 + a + (1 + a)) * (1 + a + (1 + a)))
        - (1 + 3 * a) * ((1 + a + (1 + a)) * (1 + a + (1 + a)))
        = (3 + a) * ((1 + a + (1 + a)) * (1 + a + (1 + a))) := by
      rw [← Int.sub_mul]
      have : 4 * (1 + a) - (1 + 3 * a) = 3 + a := by omega
      rw [this]
    have c2 : 4 * (1 + a) * ((3 + a) * (1 + a)) = (3 + a) * (4 * (1 + a) * (1 + a)) := by
      rw [← Int.mul_assoc, Int.mul_comm (4 * (1 + a)) (3 + a), Int.mul_assoc, Int.mul_assoc]
    omega
  rw [T13_amgm_exact_equality_deficit a (1 + a)] at h1
  have h3 : ((1 + a) - (1 + a)) * ((1 + a) - (1 + a)) = 0 := by simp
  rw [h3, Int.mul_zero] at h1
  omega
