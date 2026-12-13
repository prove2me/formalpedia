-- Prove2me | solution 2 for QuantumMarginalMonogamy.tsallis2_triangle_from_swap_shadows
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:26.227486+00:00
-- url     : https://prove2.me/submissions/327b62d2-4115-40a8-98f8-35e1d411da66

import Mathlib
import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy
theorem solution
    (s pA pB pAB : Int)
    (hSub : 0 ≤ s - pA - pB + pAB)
    (hAL1 : 0 ≤ s - pA + pB - pAB)
    (hAL2 : 0 ≤ s + pA - pB - pAB) :
    let S2A := s - pA
    let S2B := s - pB
    let S2AB := s - pAB
    S2AB ≤ S2A + S2B ∧
    S2A - S2B ≤ S2AB ∧
    S2B - S2A ≤ S2AB ∧
    (s - pA) + (s - pB) - (s - pAB) + ((s - pA) + (s - pAB) - (s - pB)) = 2 * S2A := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
