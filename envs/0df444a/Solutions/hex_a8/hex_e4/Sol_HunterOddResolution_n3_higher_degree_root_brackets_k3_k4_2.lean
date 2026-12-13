-- Prove2me | solution 2 for HunterOddResolution.n3_higher_degree_root_brackets_k3_k4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:58.584803+00:00
-- url     : https://prove2.me/submissions/6039f672-f569-4c25-8e30-268df7621691

import Mathlib
theorem solution :
    let Q6 (p q : Int) : Int :=
      p^5 + 2 * p^4 * q - 6 * p^3 * q^2 + 8 * p^2 * q^3 - 5 * p * q^4 - 6 * q^5
    let Q8 (p q : Int) : Int :=
      p^7 + 4 * p^6 * q - 12 * p^5 * q^2 + 20 * p^4 * q^3 - 25 * p^3 * q^4
      + 24 * p^2 * q^5 - 14 * p * q^6 - 8 * q^7
    Q6 142972 100000 < 0 ∧ Q6 142973 100000 > 0 ∧
    Q8 134444 100000 < 0 ∧ Q8 134445 100000 > 0 := by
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
