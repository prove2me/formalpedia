-- Prove2me | solution 3 for LovaszTriangleFree.cert_g40_circulant_triangle_free_and_11regular
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:03.293769+00:00
-- url     : https://prove2.me/submissions/f080c503-4bb1-45eb-8cb1-833302cc5efb

import Mathlib
import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4
theorem solution :
    checkCirculantTF 40 11 S40_champ = true ∧
    (S40_champ.foldl (fun acc s => acc + (if s % 2 == 0 then (1 : Int) else -1)) 0 = -9) := by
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
