-- Prove2me | solution 1 for CernyMarkovCore.master_formula_monotone_quotient_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:39:14.313995+00:00
-- url     : https://prove2.me/submissions/a2e39410-298c-4f86-b7c8-240b72c67be2

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE
import Theorems.hex_b8.hex_d4.Thm_CernyMarkovCore_mul_nonneg_of_nonneg

open CernyMarkovCore

theorem solution (m d p Q : Int)
    (hm : 2 ≤ m) (hd : 0 ≤ d) (hp : 0 < p) (hQ : 0 < Q) :
    0 < monotoneQuot2 m d p Q := by
  dsimp only [monotoneQuot2, binom2x2]
  have hd1 : d + 2 - 1 = d + 1 := by omega
  rw [hd1]
  have c0 : 2 ≤ m * (m - 1) := by
    have h1 : 1 ≤ m - 1 := by omega
    have h2 : 2 * 1 ≤ m * (m - 1) := Int.mul_le_mul hm h1 (by omega) (by omega)
    omega
  have c1 : 2 ≤ 2 * m * (d + 2) - (m + d + 4) := by
    have h1 : 0 ≤ (m - 2) * (2 * d + 3) := mul_nonneg_of_nonneg (by omega) (by omega)
    have h2 : 2 * m * (d + 2) - (m + d + 4) = (m - 2) * (2 * d + 3) + 3 * d + 2 := by
      simp only [Int.mul_add, Int.sub_mul]
      have : 2 * m * d = m * (2 * d) := by rw [Int.mul_comm 2 m, Int.mul_assoc]
      omega
    omega
  have c2 : 2 ≤ (d + 2) * (d + 1) := by
    have h1 : 2 * 1 ≤ (d + 2) * (d + 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  have t0 : 0 < m * (m - 1) * Q * Q :=
    Int.mul_pos (Int.mul_pos (by omega) hQ) hQ
  have t1 : 0 < (2 * m * (d + 2) - (m + d + 4)) * p * Q :=
    Int.mul_pos (Int.mul_pos (by omega) hp) hQ
  have t2 : 0 < (d + 2) * (d + 1) * p * p :=
    Int.mul_pos (Int.mul_pos (by omega) hp) hp
  omega
