-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_diophantine_irrationality_all_qe
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:30:08.232318+00:00
-- url     : https://prove2.me/submissions/4ef6d1ed-8655-45a4-b1ab-3fd604b7135d

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
import Theorems.hex_05.hex_13.Thm_DrgCeilingBreakersTwistedGrassmann_mul_nonneg_of_nonneg
import Theorems.hex_00.hex_ac.Thm_DrgCeilingBreakersTwistedGrassmann_mul_pos_of_pos_pos

open DrgCeilingBreakersTwistedGrassmann

theorem solution (q A : Int) (hq : q ≥ 2) (hA : A ≥ 3) :
    let D := q * q * A * A + 2 * (q - 2) * A + 1
    (q * A) * (q * A) < D ∧
    D < (q * A + 1) * (q * A + 1) ∧
    (∀ m : Int, m * m ≠ D) := by
  dsimp only
  have hlo : (q * A) * (q * A) < q * q * A * A + 2 * (q - 2) * A + 1 := by
    have h1 : (q * A) * (q * A) = q * q * A * A := by grind
    have h2 : (q - 2) * A ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
    have h3 : 2 * (q - 2) * A = 2 * ((q - 2) * A) := by grind
    omega
  have hhi : q * q * A * A + 2 * (q - 2) * A + 1 < (q * A + 1) * (q * A + 1) := by
    have h1 : (q * A + 1) * (q * A + 1) = q * q * A * A + 2 * q * A + 1 := by grind
    have h2 : 2 * (q - 2) * A = 2 * q * A - 4 * A := by grind
    omega
  refine ⟨hlo, hhi, ?_⟩
  intro m hm
  have hqA_pos : q * A > 0 := mul_pos_of_pos_pos (by omega) (by omega)
  by_cases hneg : m < 0
  · let n := -m
    have hn_pos : n > 0 := by omega
    have hnm : n * n = m * m := by grind
    by_cases hle : n ≤ q * A
    · have : n * n ≤ (q * A) * (q * A) := by
        have : (q * A - n) * (q * A + n) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
        have : (q * A - n) * (q * A + n) = (q * A) * (q * A) - n * n := by grind
        omega
      omega
    · have hge : n ≥ q * A + 1 := by omega
      have : n * n ≥ (q * A + 1) * (q * A + 1) := by
        have : (n - (q * A + 1)) * (n + (q * A + 1)) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
        have : (n - (q * A + 1)) * (n + (q * A + 1)) = n * n - (q * A + 1) * (q * A + 1) := by grind
        omega
      omega
  · by_cases hle : m ≤ q * A
    · have : m * m ≤ (q * A) * (q * A) := by
        have : (q * A - m) * (q * A + m) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
        have : (q * A - m) * (q * A + m) = (q * A) * (q * A) - m * m := by grind
        omega
      omega
    · have hge : m ≥ q * A + 1 := by omega
      have : m * m ≥ (q * A + 1) * (q * A + 1) := by
        have : (m - (q * A + 1)) * (m + (q * A + 1)) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
        have : (m - (q * A + 1)) * (m + (q * A + 1)) = m * m - (q * A + 1) * (q * A + 1) := by grind
        omega
      omega
