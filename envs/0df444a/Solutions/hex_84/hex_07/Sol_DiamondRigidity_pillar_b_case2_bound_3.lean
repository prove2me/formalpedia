-- Prove2me | solution 3 for DiamondRigidity.pillar_b_case2_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:01.185886+00:00
-- url     : https://prove2.me/submissions/fd49802c-f134-4032-a329-3597a7c88305

import Mathlib
import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset
theorem solution (n w t c_hit a_in x_ext f1_plus_a fsize : Nat)
    (hf1a : f1_plus_a + w ≥ n + 1)
    (hchit_le : c_hit ≤ t)
    (hain_le : a_in ≤ 1)
    (hx1 : x_ext ≥ 1)
    (hx2 : c_hit = t → x_ext ≥ 2)
    (hf : fsize + c_hit + a_in ≥ f1_plus_a + w + t + x_ext) :
    fsize ≥ n + 2 := by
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
