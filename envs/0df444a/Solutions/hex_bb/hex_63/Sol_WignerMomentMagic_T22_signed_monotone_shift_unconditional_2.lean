-- Prove2me | solution 2 for WignerMomentMagic.T22_signed_monotone_shift_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:46:34.559765+00:00
-- url     : https://prove2.me/submissions/7d09d47d-c42e-4578-8ccf-a3c4661ba8f7

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (D P b N u : Int)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (huP : u ≤ P) (huN : u ≤ N)
    (hCS : (P - u) * (P - u) ≤ (D + N) * (b + u)) :
    (P - N) * (P - N) ≤ (D + N) * (b + N) := by
  have hE1 : (D + N) * (b + N) = D * b + D * N + N * b + N * N := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hE2 : (P - N) * (P - N) = P * P - 2 * (P * N) + N * N := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm N P]; omega
  have hE3 : (D + N) * (b + u) = D * b + D * u + N * b + N * u := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hE4 : (P - u) * (P - u) = P * P - 2 * (P * u) + u * u := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm u P]; omega
  have hE5 : (N - u) * (D + 2 * P - u) = D * N + 2 * (P * N) - N * u - D * u - 2 * (P * u) + u * u := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
    have a1 : N * D = D * N := Int.mul_comm _ _
    have a2 : u * D = D * u := Int.mul_comm _ _
    have a3 : N * (2 * P) = 2 * (P * N) := by rw [← Int.mul_assoc, Int.mul_comm N 2, Int.mul_assoc, Int.mul_comm N P]
    have a4 : u * (2 * P) = 2 * (P * u) := by rw [← Int.mul_assoc, Int.mul_comm u 2, Int.mul_assoc, Int.mul_comm u P]
    rw [a1, a2, a3, a4]; omega
  have hnn : 0 ≤ (N - u) * (D + 2 * P - u) := Int.mul_nonneg (by omega) (by omega)
  rw [hE1, hE2]; rw [hE3, hE4] at hCS; rw [hE5] at hnn
  omega
