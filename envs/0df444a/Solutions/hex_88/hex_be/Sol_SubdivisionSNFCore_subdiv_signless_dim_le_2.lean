-- Prove2me | solution 2 for SubdivisionSNFCore.subdiv_signless_dim_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:17.914668+00:00
-- url     : https://prove2.me/submissions/07fc0a40-8d6f-435c-9026-6e6429a632fa

import Mathlib
import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore
theorem solution (n m cb k : Nat)
    (_hk : k >= 1) (hcb : cb <= n) (hm : n - cb <= m) (hble : m - (n - cb) <= n - cb) :
    (k - 1) * m + ((n - cb) - (m - (n - cb))) + (m - (n - cb)) + cb = n + (k - 1) * m := by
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
