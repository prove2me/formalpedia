-- Prove2me | solution 3 for NDLEnergy.cert_sp4_3_exact_energy_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:11.708523+00:00
-- url     : https://prove2.me/submissions/4e429846-48a6-43fd-8348-03d034781bf5

import Mathlib
import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy
theorem solution :
    (3 ^ 4 - 1) / 2 = 40 ∧
    2 * (40 - 1) - 27 = 51 ∧
    15 + 24 = 39 ∧
    24 - 15 = 9 ∧
    40 * (27 * 1 + 12 * 4) * 867 = 1000 * (51 * 51) ∧
    9 * 867 < 8 * 1000 ∧
    1000 * (8 * 39 * 39) < (9 * 39 * 39 + 16 * 40) * 867 ∧
    (51 + 15 * 5 + 24 * 1) * 17 = 50 * 51 ∧
    -- Exact 4-term Kantorovich identity: 4*2*E2 = 9 + 16*R - 16*(S - 3/4)^2 cleared by 51^2
    8 * (40 * 75) = 9 * (51 * 51) + 16 * 40 - (4 * 40 - 3 * 51) * (4 * 40 - 3 * 51) := by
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
