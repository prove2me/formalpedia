-- Prove2me | solution 2 for HypercubeStarConesSNF.hyp_star_dual_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:30.204019+00:00
-- url     : https://prove2.me/submissions/df59d436-06f0-4859-a57c-99b07d57edd9

import Mathlib
theorem solution (w1 w2 c1 c2 : Nat) :
    ((w1 + w2) % 2 = 1 → c1 = c2 → (w1 + c1) % 2 ≠ (w2 + c2) % 2) ∧
    ((w1 + w2) % 2 = 1 → (c1 + c2) % 2 = 1 → w1 % 2 ≠ w2 % 2) := by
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
