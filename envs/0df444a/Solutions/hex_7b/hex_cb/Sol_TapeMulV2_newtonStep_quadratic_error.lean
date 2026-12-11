-- Prove2me | solution 1 for TapeMulV2.newtonStep_quadratic_error
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:05:42.864631+00:00
-- url     : https://prove2.me/submissions/cb49eef2-c943-4970-aec0-f02a2647d34e

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_23.hex_69.Thm_TapeMulV2_newtonStep_ge_isqrt

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (N r d : Nat) (hr : r * r ≤ N)
    (hup : N < (r + 1) * (r + 1)) (hd : 1 ≤ d) :
    2 * (r + d) * (newtonStep N (r + d) - r) ≤ d * d + 2 * r := by
  have hpos : 0 < r + d := by omega
  have hge : r ≤ newtonStep N (r + d) := newtonStep_ge_isqrt N (r + d) r hpos hr
  have h2step : 2 * newtonStep N (r + d) ≤ (r + d) + N / (r + d) := by
    unfold newtonStep; omega
  have hsub : 2 * (newtonStep N (r + d) - r) ≤ (r + d) + N / (r + d) - 2 * r := by omega
  have hmul : 2 * (r + d) * (newtonStep N (r + d) - r) =
      (r + d) * (2 * (newtonStep N (r + d) - r)) := by
    rw [Nat.mul_comm 2 (r + d), Nat.mul_assoc]
  have hmul2 : (r + d) * (2 * (newtonStep N (r + d) - r)) ≤
      (r + d) * ((r + d) + N / (r + d) - 2 * r) := Nat.mul_le_mul_left _ hsub
  have hdm : (r + d) * (N / (r + d)) ≤ N := Nat.mul_div_le N (r + d)
  have hNle : N ≤ r * r + 2 * r := by
    have hexp : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega
  have halg : (r + d) * ((r + d) + N / (r + d) - 2 * r) + (r + d) * (2 * r) =
      (r + d) * (r + d) + (r + d) * (N / (r + d)) := by
    have hge2r : 2 * r ≤ (r + d) + N / (r + d) := by
      have : 2 * r ≤ 2 * newtonStep N (r + d) := Nat.mul_le_mul_left 2 hge
      omega
    rw [← Nat.mul_add, Nat.sub_add_cancel hge2r, Nat.mul_add]
  have hsq : (r + d) * (r + d) = r * r + 2 * r * d + d * d := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hcomm : d * r = r * d := Nat.mul_comm d r
    have h2rd : 2 * r * d = r * d + r * d := by rw [Nat.mul_assoc, Nat.two_mul]
    omega
  have h2r : (r + d) * (2 * r) = 2 * r * r + 2 * r * d := by
    rw [Nat.add_mul]
    have h1 : r * (2 * r) = 2 * r * r := by rw [Nat.mul_comm r (2 * r), Nat.mul_assoc]
    have h2 : d * (2 * r) = 2 * r * d := by
      rw [Nat.mul_comm d (2 * r), Nat.mul_assoc]
    omega
  have h2rr : 2 * r * r = r * r + r * r := by rw [Nat.mul_assoc, Nat.two_mul]
  omega
