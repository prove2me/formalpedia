-- Prove2me | solution 2 for Airr_9SJV2G.CliffordOddLocaliser.odd_localiser_pythagorean_n3_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:57.462517+00:00
-- url     : https://prove2.me/submissions/176fe848-a2bc-47e0-a299-1026d84ba939

import Mathlib
import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt
theorem solution :
    (∀ r c : Fin 6, pyth6M r c = pyth6M c r) ∧
    (∀ r c : Fin 6,
      mat6MulI (mat6MulI (mat6ShiftI pyth6M (-5)) (mat6ShiftI pyth6M (-1)))
        (mat6ShiftI pyth6M 4) r c = 0) ∧
    mat6TrI pyth6M = 0 ∧
    mat6TrI (mat6MulI pyth6M pyth6M) = 60 ∧
    mat6TrI (mat6MulI (mat6MulI pyth6M pyth6M) pyth6M) = 0 ∧
    mat6TrI (mat6MulI (mat6MulI pyth6M pyth6M) (mat6MulI pyth6M pyth6M)) = 1140 := by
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
