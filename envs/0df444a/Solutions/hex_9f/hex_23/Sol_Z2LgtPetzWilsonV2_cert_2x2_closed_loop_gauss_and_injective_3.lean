-- Prove2me | solution 3 for Z2LgtPetzWilsonV2.cert_2x2_closed_loop_gauss_and_injective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:15.169709+00:00
-- url     : https://prove2.me/submissions/d9d07b5e-3a20-4792-b1c1-bc277997af5d

import Mathlib
import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2
theorem solution :
    (∀ s : Fin 16, ∀ v : Fin 9, starParity2x2 s v = false) ∧
    (∀ s1 s2 : Fin 16, linkMask2x2 s1 = linkMask2x2 s2 → s1 = s2) := by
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
