-- Prove2me | solution 3 for Z2LgtPetzWilsonV2.cert_4x1_closed_loop_gauss_and_injective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:16.001209+00:00
-- url     : https://prove2.me/submissions/6baaadff-1aae-4569-bd0b-77a3c288d7c6

import Mathlib
import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2
theorem solution :
    (∀ s : Fin 16, ∀ v : Fin 10, starParity4x1 s v = false) ∧
    (∀ s1 s2 : Fin 16, linkMask4x1 s1 = linkMask4x1 s2 → s1 = s2) := by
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
