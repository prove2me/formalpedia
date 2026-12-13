-- Prove2me | solution 2 for LatinSquareMOLSSNFCore.t08_n6_l3_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:58.27499+00:00
-- url     : https://prove2.me/submissions/c2fe5930-e078-425c-a83d-7c8d40bdc073

import Mathlib
import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore
theorem solution :
    distUnitExp 6 = 20 ∧ distMidExp 6 = 15 ∧ distTopFactor 6 = 55 ∧
    (12 + 1 + 2 + 6 + 2 + 2 + 10 + 1 : Nat) = 36 ∧
    (13 + 1 + 1 + 6 + 2 + 12 + 1 : Nat) = 36 := by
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
