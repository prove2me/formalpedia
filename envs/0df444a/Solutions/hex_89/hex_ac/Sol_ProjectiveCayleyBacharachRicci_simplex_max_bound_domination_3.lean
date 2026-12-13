-- Prove2me | solution 3 for ProjectiveCayleyBacharachRicci.simplex_max_bound_domination
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:38.370702+00:00
-- url     : https://prove2.me/submissions/48ab6426-5733-4308-bcfd-ff57a97daeb0

import Mathlib
import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci
theorem solution (k_simp k_para : Int) (hs : 0 < k_simp) (hp : 0 < k_para) :
    0 < max k_simp k_para ∧ k_simp ≤ max k_simp k_para ∧ k_para ≤ max k_simp k_para := by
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
