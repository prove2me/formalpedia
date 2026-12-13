-- Prove2me | solution 3 for ParityEntropyCodeV3.cert_hamming743_code_parameters
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.857327+00:00
-- url     : https://prove2.me/submissions/0065a52a-b5a1-4e1c-a6d2-cdb87a446cca

import Mathlib
import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3
theorem solution :
    ((List.range 128).filter isHamming743).length = 16 ∧
    (((List.range 128).filter (fun x => isHamming743 x && x != 0)).all
      (fun x => 3 ≤ popcount 7 x)) = true ∧
    (hamming743Duals.all (fun c => popcount 7 c == 4)) = true ∧
    (hamming743Duals.all (fun c =>
      ((List.range 128).filter isHamming743).all (fun x => (popcount 7 (x &&& c)) % 2 == 0))) = true ∧
    (7 * (2 - 1) = 7 ∧ 2 * (2 - 1) + 1 * 8 = 10) := by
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
