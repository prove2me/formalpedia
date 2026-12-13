-- Prove2me | solution 2 for QuantumThermomajorization.classical_4block_zero_marginal_doubling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:52.117339+00:00
-- url     : https://prove2.me/submissions/969be537-61c0-476b-903e-1370808e8ab5

import Mathlib
theorem solution (delta a b c d : Int)
    (hdelta : 0 < delta)
    (h1 : a ≤ -delta)
    (hrow : a + b = 0)
    (hcol : a + c = 0)
    (hcomp : a + b + c + d = 0) :
    delta ≤ -a ∧
    delta ≤ b ∧
    delta ≤ c ∧
    delta ≤ -d ∧
    4 * delta ≤ (-a) + b + c + (-d) ∧
    0 < (-a) + b + c + (-d) := by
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
