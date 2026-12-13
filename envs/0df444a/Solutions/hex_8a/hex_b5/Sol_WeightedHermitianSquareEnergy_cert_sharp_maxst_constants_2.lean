-- Prove2me | solution 2 for WeightedHermitianSquareEnergy.cert_sharp_maxst_constants
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.226067+00:00
-- url     : https://prove2.me/submissions/4bd28901-d4a7-466e-8023-fc7fae8ec4d4

import Mathlib
theorem solution :
    -- n = 3: 2*(sqrt(2) - 1) in (828425/10^6, 828435/10^6) <=> (2828425)^2 < 8 * (10^6)^2 < (2828435)^2
    ((2828425 : Nat) ^ 2 < 8 * 1000000 ^ 2 ∧ 8 * 1000000 ^ 2 < (2828435 : Nat) ^ 2) ∧
    -- n = 4: sqrt(3) - 1 in (732045/10^6, 732055/10^6) <=> (1732045)^2 < 3 * (10^6)^2 < (1732055)^2
    ((1732045 : Nat) ^ 2 < 3 * 1000000 ^ 2 ∧ 3 * 1000000 ^ 2 < (1732055 : Nat) ^ 2) ∧
    -- n = 5, 10, 17: exact d = r^2 and 2 / (r + 1) = p / q
    (4 = 2 ^ 2 ∧ 2 * 3 = 2 * (2 + 1) ∧ 9 = 3 ^ 2 ∧ 2 * 2 = 1 * (3 + 1) ∧ 16 = 4 ^ 2 ∧ 2 * 5 = 2 * (4 + 1)) ∧
    -- Delta = 3 Ramanujan bound (4*sqrt(2)-2)/7 in (522405/10^6, 522415/10^6) <=> (5656835)^2 < 32*(10^6)^2 < (5656905)^2
    ((5656835 : Nat) ^ 2 < 32 * 1000000 ^ 2 ∧ 32 * 1000000 ^ 2 < (5656905 : Nat) ^ 2) := by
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
