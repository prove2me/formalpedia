-- Prove2me | solution 1 for MagneticBrouwerK43.thm1_edgewise_cross_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:19:22.331017+00:00
-- url     : https://prove2.me/submissions/f0bd9ce4-00c3-4f7a-9f91-7179add4dd7d

import Theorems.hex_05.hex_d2.Thm_MagneticBrouwerK43_sq_nonneg_int

open MagneticBrouwerK43

theorem solution
    (D w1 w2 A B : Int) (h1 : w1 ≤ D) (h2 : w2 ≤ D) :
    (w1 * w2 - D * (w1 + w2 - D) = (D - w1) * (D - w2)) ∧
    (0 ≤ w1 * w2 - D * (w1 + w2 - D)) ∧
    (A * A - 4 * A * B + 4 * B * B = (A - 2 * B) * (A - 2 * B)) ∧
    (4 * A * B - A * A ≤ 4 * B * B) := by
  have hid1 : w1 * w2 - D * (w1 + w2 - D) = (D - w1) * (D - w2) := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    have hc : w1 * D = D * w1 := Int.mul_comm w1 D
    omega
  have hnn1 : 0 ≤ w1 * w2 - D * (w1 + w2 - D) := by
    rw [hid1]; exact Int.mul_nonneg (by omega) (by omega)
  have hid2 : A * A - 4 * A * B + 4 * B * B = (A - 2 * B) * (A - 2 * B) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have c1 : A * (2 * B) = 2 * (A * B) := Int.mul_left_comm A 2 B
    have c2 : B * A = A * B := Int.mul_comm B A
    have c3 : B * (2 * B) = 2 * (B * B) := Int.mul_left_comm B 2 B
    omega
  have hle2 : 4 * A * B - A * A ≤ 4 * B * B := by
    have hsq := sq_nonneg_int (A - 2 * B)
    omega
  exact ⟨hid1, hnn1, hid2, hle2⟩
