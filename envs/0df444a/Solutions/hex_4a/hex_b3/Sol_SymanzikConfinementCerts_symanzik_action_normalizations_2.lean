-- Prove2me | solution 2 for SymanzikConfinementCerts.symanzik_action_normalizations
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.688147+00:00
-- url     : https://prove2.me/submissions/eb3159a0-3609-442b-a013-f2a1afd3fca6

import Mathlib
import Definitions.hex_f8.hex_b4.Def_SymanzikConfinementCerts_8SYSQ0

open SymanzikConfinementCerts
theorem solution :
    -- Luscher-Weisz: 5/3 - 8/12 = 1
    (5 * 12 - 8 * 1 * 3 == 3 * 12) &&
    -- Iwasaki: 456/125 - 8 * 331/1000 = 1
    (456 * 1000 - 8 * 331 * 125 == 125 * 1000) &&
    -- DBW2: 7668/625 - 8 * 7043/5000 = 1
    (7668 * 5000 - 8 * 7043 * 625 == 625 * 5000) = true := by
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
