-- Prove2me | solution 1 for YM190.wv32_universal_cramer_suboptimality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:55:19.56735+00:00
-- url     : https://prove2.me/submissions/34c21df9-52b0-432d-9caf-c825bab42de1

import Theorems.hex_ca.hex_4e.Thm_YM190_add_le_add_left_c
import Theorems.hex_d3.hex_b7.Thm_YM190_add_le_add_right_c
import Theorems.hex_fe.hex_41.Thm_YM190_add_mul_c
import Theorems.hex_87.hex_16.Thm_YM190_le_trans_c
import Theorems.hex_bb.hex_35.Thm_YM190_mul_add_c
import Theorems.hex_5f.hex_6a.Thm_YM190_mul_assoc_c
import Theorems.hex_9f.hex_63.Thm_YM190_mul_le_mul_left_c
import Theorems.hex_8e.hex_a4.Thm_YM190_mul_le_mul_right_c
import Theorems.hex_88.hex_ec.Thm_YM190_mul_pos_c

open YM190

theorem solution (p q D : Nat) (hD : 1 ≤ D) (hfront : 8 * p + 84 * q ≤ D) :
    (16 * 14 + 12 * 2 * 12 = 16 * 32) ∧
    (24 * 14 = 16 * 21) ∧
    (7 * 3 - 4 * 2 = 13) ∧
    (7 * 17 - 4 * 4 = 103) ∧
    (8 * (13 * p + 103 * q) + 11 * D ≤ 24 * D) ∧
    (8 * (13 * p + 103 * q) + 1 ≤ 8 * (3 * D)) := by
  have h1 : 8 * (13 * p + 103 * q) = 104 * p + 824 * q := by
    rw [mul_add_c, ← mul_assoc_c, ← mul_assoc_c]
  have h2 : 104 * p + 824 * q ≤ 104 * p + 1092 * q :=
    add_le_add_left_c (mul_le_mul_right_c q (by decide)) (104 * p)
  have h3 : 104 * p + 1092 * q = 13 * (8 * p + 84 * q) := by
    rw [mul_add_c, ← mul_assoc_c, ← mul_assoc_c]
  have h4 : 13 * (8 * p + 84 * q) ≤ 13 * D := mul_le_mul_left_c 13 hfront
  have h8 : 8 * (13 * p + 103 * q) ≤ 13 * D := le_trans_c (h1 ▸ h2) (h3 ▸ h4)
  have hmargin : 8 * (13 * p + 103 * q) + 11 * D ≤ 24 * D := by
    have hsum : 13 * D + 11 * D = 24 * D := by rw [← add_mul_c]
    rw [← hsum]
    exact add_le_add_right_c h8 (11 * D)
  have hstrict : 8 * (13 * p + 103 * q) + 1 ≤ 8 * (3 * D) := by
    have hpos : 1 ≤ 11 * D := mul_pos_c (by decide) hD
    have h24 : 24 * D = 8 * (3 * D) := by rw [← mul_assoc_c]
    rw [← h24]
    exact le_trans_c (add_le_add_left_c hpos (8 * (13 * p + 103 * q))) hmargin
  exact ⟨rfl, rfl, rfl, rfl, hmargin, hstrict⟩
