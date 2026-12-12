-- Prove2me | solution 1 for ConjectureCSharpExt.covering_union_bound_min_6_factors
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:27:53.562612+00:00
-- url     : https://prove2.me/submissions/16d9be96-8524-47df-822b-986d1b63aff8

import Definitions.hex_28.hex_b3.Def_ConjectureCSharpExt_94DRKF

open ConjectureCSharpExt

theorem solution
    (a k sumK : Nat)
    (ha : 2 ≤ a)
    (hk_pos : 1 ≤ k)
    (hcover : a + k ≤ 1 + sumK)
    (hidx5 : 5 * sumK ≤ k * a) :
    6 ≤ k := by
  cases Nat.lt_or_ge k 6 with
  | inr hge => exact hge
  | inl hlt =>
    have hka : k * a ≤ 5 * a := Nat.mul_le_mul_right a (by omega)
    have h5c : 5 * (a + k) ≤ 5 * (1 + sumK) := Nat.mul_le_mul_left 5 hcover
    have h1 : 5 * a + 5 * k ≤ 5 + 5 * sumK := by
      rw [Nat.mul_add, Nat.mul_add] at h5c
      omega
    have h2 : 5 * a + 5 * k ≤ 5 + k * a := Nat.le_trans h1 (by omega)
    have hk1 : k = 1 := by omega
    subst hk1
    simp only [Nat.one_mul] at h2
    omega
