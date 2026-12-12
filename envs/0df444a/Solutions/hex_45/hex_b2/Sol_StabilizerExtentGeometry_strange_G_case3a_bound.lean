-- Prove2me | solution 1 for StabilizerExtentGeometry.strange_G_case3a_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:08:10.599067+00:00
-- url     : https://prove2.me/submissions/14332c10-67a1-4eac-87ae-1236b8a9759e

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A
import Theorems.hex_48.hex_11.Thm_StabilizerExtentGeometry_pow_add2_mul

open StabilizerExtentGeometry

theorem solution (n k : Nat) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    3 * G_strange (n - 1) (k - 1) ≤ G_strange n k := by
  unfold G_strange
  by_cases hev : k % 2 = 0
  · have hodd : (k - 1) % 2 ≠ 0 := by omega
    have hn2 : 2 ≤ n := by omega
    have hdiv : (k - 1) / 2 + 1 = k / 2 := by omega
    simp only [hev, hodd, ↓reduceIte]
    rw [hdiv]
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub, pow_add2_mul 2 n hn2]
    have h4 : (2 * 2) * 2 ^ (n - 2) * 3 ^ (k / 2) = 4 * (2 ^ (n - 2) * 3 ^ (k / 2)) := by
      have h22 : (2 * 2 : Nat) = 4 := rfl
      rw [h22]; ac_rfl
    rw [h4]
    exact Nat.mul_le_mul_right _ (by decide)
  · have hprev_ev : (k - 1) % 2 = 0 := by omega
    have hdiv : (k - 1) / 2 = k / 2 := by omega
    simp only [hev, hprev_ev, ↓reduceIte]
    rw [hdiv]
    have h3 : 3 ^ (k / 2 + 1) = 3 * 3 ^ (k / 2) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [h3]
    have heq : 3 * (2 ^ (n - 1) * 3 ^ (k / 2)) = 2 ^ (n - 1) * (3 * 3 ^ (k / 2)) := by ac_rfl
    omega
