-- Prove2me | solution 3 for QuditBH.rational_n3_separation_certificate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.344078+00:00
-- url     : https://prove2.me/submissions/cea6ba43-d983-4b06-9bb5-5acd295b293b

import Mathlib
import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution :
    let floors : List (Nat × Nat) :=
      [(24, 69), (30, 93), (32, 101),
       (40, 136), (0, 0), (30, 93),
       (18, 47), (40, 136), (24, 69)]
    let sLow : Nat := floors.foldl (fun acc p => acc + p.2) 0
    (floors.all (fun p => p.2 ^ 3 <= p.1 ^ 4)) = true ∧
    (3 * sLow) ^ 3 > 63 ^ 4 * 5 ^ 4 ∧
    (21 : Nat) ^ 2 > 3 * 10 ^ 2 := by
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
