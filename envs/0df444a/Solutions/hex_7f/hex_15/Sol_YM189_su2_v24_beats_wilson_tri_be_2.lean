-- Prove2me | solution 2 for YM189.su2_v24_beats_wilson_tri_be
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.848859+00:00
-- url     : https://prove2.me/submissions/3e41ff80-0ffa-49ae-8127-8e1f93ee63b6

import Mathlib
theorem solution :
    let p := 2131
    let q := 20000
    -- (a) 9*q^2 > 110*p^2 and 5292 * p^2 * q^2 < (9*q^2 - 110*p^2)^2  <=>  alpha_{V_24}(2131/20000) < 1!
    (110 * p * p < 9 * q * q) ∧
    (5292 * p * p * q * q < (9 * q * q - 110 * p * p) * (9 * q * q - 110 * p * p)) ∧
    -- (b) Strictly > 2.983 * (1/28) (Symanzik BE):
    (p * 28 * 1000 > 2983 * q) ∧
    -- (c) Strictly > 1.168 * (sqrt(3)/19) (1-link Poincare): (19*p*1000)^2 > 3*(1168*q)^2
    ((19 * p * 1000) * (19 * p * 1000) > 3 * (1168 * q) * (1168 * q)) ∧
    -- (d) Strictly > 1.278 * (1/12) (unimproved D_4 Wilson-Tri 1-link BE!):
    (p * 12 * 1000 > 1278 * q) := by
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
