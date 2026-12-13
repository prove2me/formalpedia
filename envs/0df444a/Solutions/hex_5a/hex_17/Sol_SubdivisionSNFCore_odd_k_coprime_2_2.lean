-- Prove2me | solution 2 for SubdivisionSNFCore.odd_k_coprime_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:37:34.670017+00:00
-- url     : https://prove2.me/submissions/948de53a-73e5-40d5-b7ab-92279b9ee521

import Mathlib
import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore
theorem solution (t : Nat) :
    ((2 * t + 1 : Int) % 2) = 1 := by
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
