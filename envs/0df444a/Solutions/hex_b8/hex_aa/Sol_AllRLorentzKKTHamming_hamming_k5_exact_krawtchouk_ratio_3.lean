-- Prove2me | solution 3 for AllRLorentzKKTHamming.hamming_k5_exact_krawtchouk_ratio
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:12.468733+00:00
-- url     : https://prove2.me/submissions/ba724d9a-cfef-45bb-96e7-88228279d715

import Mathlib
import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    let k := 5
    let eval (j : Nat) := krawtchoukRow k 4 j
    let tot := (List.range (k + 1)).foldl (fun acc j => acc + binom k j * (eval j) ^ 2) 0
    let sm  := (List.range (k + 1)).foldl (fun acc j =>
      let v := eval j; if v < 0 then acc + binom k j * v ^ 2 else acc) 0
    16 * sm = 9 * tot := by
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
