-- Prove2me | solution 1 for YMPolyakovPhase.contour_tail_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:04:12.757717+00:00
-- url     : https://prove2.me/submissions/e0f5ea95-779f-4a86-b929-90c30c5ff96a

import Definitions.hex_0e.hex_4e.Def_PolyakovPhaseCerts_8RE990

open YMPolyakovPhase

theorem solution (D k r_num r_den : Nat) (hk : k >= 2 * D)
    (hr : r_num * (2 * D + 1) <= 2 * D * r_den) :
    (k + 1) * r_num <= k * r_den := by
  have h1 : (k + 1) * r_num * (2 * D) <= k * r_num * (2 * D + 1) := by
    have hL : (k + 1) * r_num * (2 * D) = (k * (2 * D) + 2 * D) * r_num := by
      rw [Nat.mul_right_comm, Nat.add_mul, Nat.one_mul]
    have hR : k * r_num * (2 * D + 1) = (k * (2 * D) + k) * r_num := by
      rw [Nat.mul_right_comm, Nat.mul_add, Nat.mul_one]
    rw [hL, hR]
    exact Nat.mul_le_mul_right r_num (Nat.add_le_add_left hk (k * (2 * D)))
  have h2 : k * r_num * (2 * D + 1) <= k * (2 * D * r_den) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left k hr
  have h3 : (k + 1) * r_num * (2 * D) <= (k * r_den) * (2 * D) := by
    have hswap : k * (2 * D * r_den) = (k * r_den) * (2 * D) := by
      rw [Nat.mul_comm (2 * D) r_den, ← Nat.mul_assoc]
    exact Nat.le_trans h1 (hswap ▸ h2)
  cases D with
  | zero =>
    simp at hr
    cases r_num with
    | zero => simp
    | succ m => simp at hr
  | succ D' =>
    have hpos : 2 * (D' + 1) > 0 := by omega
    exact Nat.le_of_mul_le_mul_right h3 hpos
