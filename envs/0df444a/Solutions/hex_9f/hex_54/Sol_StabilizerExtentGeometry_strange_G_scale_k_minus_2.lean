-- Prove2me | solution 1 for StabilizerExtentGeometry.strange_G_scale_k_minus_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:07:36.610453+00:00
-- url     : https://prove2.me/submissions/c24b2d44-b87d-496d-888a-4409d482fae6

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A
import Theorems.hex_66.hex_92.Thm_StabilizerExtentGeometry_pow_succ_mul

open StabilizerExtentGeometry

theorem solution (n k : Nat) (hn : 1 ≤ n) (hk1 : 2 ≤ k) (hk2 : k ≤ 2 * n) :
    6 * G_strange (n - 1) (k - 2) = G_strange n k := by
  unfold G_strange
  have hmod : (k - 2) % 2 = k % 2 := by omega
  have hdiv : (k - 2) / 2 + 1 = k / 2 := by omega
  rw [hmod]
  split
  · next hev =>
    rw [pow_succ_mul 2 n hn]
    have h3 : 3 ^ (k / 2) = 3 * 3 ^ ((k - 2) / 2) := by
      rw [← hdiv, Nat.pow_succ, Nat.mul_comm]
    rw [h3]
    have h6 : (6 : Nat) = 2 * 3 := rfl
    rw [h6]; ac_rfl
  · next hodd =>
    have hn1 : 1 ≤ n - 1 := by omega
    rw [pow_succ_mul 2 (n - 1) hn1]
    have hdiv2 : (k - 2) / 2 + 1 + 1 = k / 2 + 1 := by omega
    have h3 : 3 ^ (k / 2 + 1) = 3 * 3 ^ ((k - 2) / 2 + 1) := by
      rw [← hdiv2, Nat.pow_succ, Nat.mul_comm]
    rw [h3]
    have h6 : (6 : Nat) = 2 * 3 := rfl
    rw [h6]; ac_rfl
