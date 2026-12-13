-- Prove2me | solution 2 for Z2LgtCmiV2.nonmonotone_crossover_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:28.206111+00:00
-- url     : https://prove2.me/submissions/ae7a6326-7213-4c12-9be7-211c939342d0

import Mathlib
import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2
theorem solution
    (g1 g2 g3 d1 d2 d3 s1 s2 s3 : Int)
    (_hg12 : g1 < g2) (_hg23 : g2 < g3)
    (hs12 : s1 < s2) (hs23 : s2 < s3)
    (hd12 : d1 > d2) (_hd23 : d2 < d3) :
    ¬ (d1 ≤ d2 ∧ d2 ≤ d3) ∧ (s1 < s2 ∧ s2 < s3) := by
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
