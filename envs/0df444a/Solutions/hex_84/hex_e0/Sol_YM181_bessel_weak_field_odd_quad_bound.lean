-- Prove2me | solution 1 for YM181.bessel_weak_field_odd_quad_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:17:19.837689+00:00
-- url     : https://prove2.me/submissions/22e2a598-8e8a-4a19-b360-cd07d5852263

import Theorems.hex_3f.hex_e5.Thm_YM181_add_le_add_right_c
import Theorems.hex_00.hex_d1.Thm_YM181_add_mul_c
import Theorems.hex_6b.hex_b9.Thm_YM181_mul_le_mul_left_c
import Theorems.hex_b6.hex_36.Thm_YM181_mul_le_mul_right_c

open YM181

theorem solution (sn sd : Nat) (h : sn ≤ sd) :
    32 * sn * sd + 4 * sd * sd ≤ 36 * sd * sd := by
  have h1 : 32 * sn ≤ 32 * sd := mul_le_mul_left_c 32 h
  have h2 : 32 * sn * sd ≤ 32 * sd * sd := mul_le_mul_right_c sd h1
  have h3 : 32 * sn * sd + 4 * sd * sd ≤ 32 * sd * sd + 4 * sd * sd :=
    add_le_add_right_c h2 (4 * sd * sd)
  have h4 : 32 * sd * sd + 4 * sd * sd = 36 * sd * sd := by
    rw [← add_mul_c (32 * sd) (4 * sd) sd, ← add_mul_c 32 4 sd]
  exact Eq.subst (motive := fun x => 32 * sn * sd + 4 * sd * sd ≤ x) h4 h3
