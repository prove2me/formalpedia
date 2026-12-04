-- Prove2me | solution 2 for LefebvreLemmas.alg_large_subgroup_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:42:27.407699+00:00
-- url     : https://prove2.me/submissions/1af5d311-f99f-4f57-819b-e8e1c464b19c

import Mathlib

set_option autoImplicit false

theorem solution {G : Type*} [Group G] [Finite G] (H : Subgroup G) (hH : Nat.card G < 2 * Nat.card H) :
    H = ⊤ := by
  by_contra hne
  have e := H.card_mul_index
  have hi : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h1 : H.index ≠ 1 := fun h => hne (Subgroup.index_eq_one.mp h)
  have h2 : 2 ≤ H.index := by omega
  have h3 : 2 * Nat.card H ≤ Nat.card G :=
    calc 2 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ h2
      _ = Nat.card G := by rw [mul_comm, e]
  omega
