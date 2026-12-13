-- Prove2me | solution 3 for GlobalRatioMonotonicity.cor24_corrected_constant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:57.40619+00:00
-- url     : https://prove2.me/submissions/eab4144a-baae-43a0-bbe0-5b052dd15393

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity
theorem solution :
    let invz : Rat := 1 / 20
    let pref : Rat := 1 + invz / 2 + (3 / 8) * invz * invz
    let cross : Rat := (51 / 256 : Rat) + (45 / 1024 : Rat) * invz
    let num : Rat := pref * (102 / 100) + (84 / 100) + cross
    let den : Rat := 97 / 100
    cross = (825 / 4096 : Rat) ∧
    num / den = (5344953 / 2483200 : Rat) ∧
    num / den < (216 / 100 : Rat) ∧ (216 / 100 : Rat) < (5 / 2 : Rat) := by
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
