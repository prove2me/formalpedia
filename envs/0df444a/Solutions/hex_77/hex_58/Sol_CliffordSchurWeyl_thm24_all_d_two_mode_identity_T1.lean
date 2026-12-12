-- Prove2me | solution 1 for CliffordSchurWeyl.thm24_all_d_two_mode_identity_T1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:33:24.766747+00:00
-- url     : https://prove2.me/submissions/a9f14558-2b70-4b67-b67d-90c4fdea4f8b

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_b2.hex_f8.Thm_CliffordSchurWeyl_mul_cp

open CliffordSchurWeyl

theorem solution (d : Int) :
    let m22_num := 3 * (d * d * d * d) - 16 * (d * d - 1)
    let m14_num := 3 * (d * d * d * d) - 15 * (d * d * d) + 2 * (d * d) + 48 * d - 32
    let lam_num := 3 * (d * d * d * d) - 5 * (d * d * d) - 20 * (d * d) + 8 * d + 16
    2 * (d - 3) * m22_num + d * m14_num = 3 * (d - 2) * lam_num := by
  dsimp only
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
  have c3 : d * (3 * (d * d * d * d)) = 3 * (d * (d * d * d * d)) := by ac_rfl
  have c4 : d * (15 * (d * d * d)) = 15 * (d * d * d * d) := by ac_rfl
  have c5 : d * (2 * (d * d)) = 2 * (d * d * d) := by ac_rfl
  have c6 : d * (48 * d) = 48 * (d * d) := by ac_rfl
  have c11 : 2 * d * (3 * (d * d * d * d)) = 6 * (d * (d * d * d * d)) := by
    rw [mul_cp]; rfl
  have c12 : 2 * d * (16 * (d * d)) = 32 * (d * d * d) := by
    calc 2 * d * (16 * (d * d)) = (2 * 16) * (d * d * d) := by ac_rfl
      _ = 32 * (d * d * d) := rfl
  have c13 : 3 * d * (3 * (d * d * d * d)) = 9 * (d * (d * d * d * d)) := by
    rw [mul_cp]; rfl
  have c14 : 3 * d * (5 * (d * d * d)) = 15 * (d * d * d * d) := by
    calc 3 * d * (5 * (d * d * d)) = (3 * 5) * (d * d * d * d) := by ac_rfl
      _ = 15 * (d * d * d * d) := rfl
  have c15 : 3 * d * (20 * (d * d)) = 60 * (d * d * d) := by
    calc 3 * d * (20 * (d * d)) = (3 * 20) * (d * d * d) := by ac_rfl
      _ = 60 * (d * d * d) := rfl
  have c16 : 3 * d * (8 * d) = 24 * (d * d) := by rw [mul_cp]; rfl
  rw [c3, c4, c5, c6, c11, c12, c13, c14, c15, c16]
  omega
