-- Prove2me | solution 1 for MagneticBrouwerK43.thm6_singer_etf_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:20:46.367758+00:00
-- url     : https://prove2.me/submissions/6dc7d3fa-fbc6-448a-ad31-b7e2bba8ab38

import Theorems.hex_05.hex_d2.Thm_MagneticBrouwerK43_sq_nonneg_int

open MagneticBrouwerK43

theorem solution (q m : Int) (hq : 1 ≤ q) :
    let n := q * q * q + q * q + q + 1
    let x := q * q + q + 1
    let N := m * n
    let k := N - x
    ((N * (N - 1) - 2 * x * (N - m * (q * q + 1))) - k * (k + 1) =
      (2 * m - 1) * (q * q * q * q) - 2 * (q * q * q) + (2 * m - 2) * (q * q) - q) ∧
    (0 < (3 * (q * q * q * q) - 2 * (q * q * q) + 2 * (q * q) - q) -
         3 * (q * (q - 1) * (q * q - q + 1))) := by
  intro n x N k
  have hstep1 : (N * (N - 1) - 2 * x * (N - m * (q * q + 1))) - k * (k + 1) =
      2 * m * (x * (q * q + 1) - n) - x * (x - 1) := by
    have hk : k = N - x := rfl
    have hN : N = m * n := rfl
    rw [hk]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_one, Int.mul_assoc]
    have c1 : N * x = x * N := Int.mul_comm N x
    have c2 : x * (m * (q * q)) = m * (x * (q * q)) := Int.mul_left_comm x m _
    have c3 : x * m = m * x := Int.mul_comm x m
    rw [hN] at c1 ⊢
    have c4 : m * (n * x) = x * (m * n) := by rw [← Int.mul_assoc, c1]
    omega
  have hfac1 : x * (q * q + 1) - n = q * q * q * q + q * q := by
    change (q * q + q + 1) * (q * q + 1) - (q * q * q + q * q + q + 1) = q * q * q * q + q * q
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_assoc]
    omega
  have hfac2 : x * (x - 1) = q * q * q * q + 2 * (q * q * q) + 2 * (q * q) + q := by
    change (q * q + q + 1) * (q * q + q + 1 - 1) = q * q * q * q + 2 * (q * q * q) + 2 * (q * q) + q
    have hs : q * q + q + 1 - 1 = q * q + q := by omega
    rw [hs]
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_assoc]
    omega
  have hmain : (N * (N - 1) - 2 * x * (N - m * (q * q + 1))) - k * (k + 1) =
      (2 * m - 1) * (q * q * q * q) - 2 * (q * q * q) + (2 * m - 2) * (q * q) - q := by
    rw [hstep1, hfac1, hfac2]
    simp only [Int.mul_add, Int.sub_mul, Int.one_mul, Int.mul_assoc]
    omega
  have hdom : 0 < (3 * (q * q * q * q) - 2 * (q * q * q) + 2 * (q * q) - q) -
      3 * (q * (q - 1) * (q * q - q + 1)) := by
    have ht : q * (q - 1) * (q * q - q + 1) = q * q * q * q - 2 * (q * q * q) + 2 * (q * q) - q := by
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_one, Int.mul_assoc]
      omega
    rw [ht]
    have hq2 : q * q ≤ q * q * q := by
      have h := Int.mul_nonneg (sq_nonneg_int q) (by omega : 0 ≤ q - 1)
      rw [Int.mul_sub] at h; omega
    omega
  exact ⟨hmain, hdom⟩
