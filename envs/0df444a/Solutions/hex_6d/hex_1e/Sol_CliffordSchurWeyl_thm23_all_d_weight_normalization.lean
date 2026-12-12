-- Prove2me | solution 1 for CliffordSchurWeyl.thm23_all_d_weight_normalization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:33:07.928272+00:00
-- url     : https://prove2.me/submissions/bf590b5a-c5da-4389-9d58-313eccded6cd

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq

open CliffordSchurWeyl

theorem solution (d : Int) :
    (2 * ((d - 3) * (d + 2)) + d * (d - 4) = 3 * (d * d - 2 * d - 4)) ∧
    (2 * d * (d - 3) - (d - 2) * (d - 2) = d * d - 2 * d - 4) := by
  refine ⟨?_, ?_⟩
  · simp only [Int.sub_mul, Int.mul_add, Int.mul_sub]; omega
  · rw [mul_sub_sq d 2]
    simp only [Int.mul_sub]
    have c1 : 2 * d * d = 2 * (d * d) := by ac_rfl
    have c2 : 2 * d * 3 = 6 * d := by ac_rfl
    rw [c1, c2]; omega
