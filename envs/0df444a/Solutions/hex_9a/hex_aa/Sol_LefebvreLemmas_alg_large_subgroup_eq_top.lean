-- Prove2me | solution 1 for LefebvreLemmas.alg_large_subgroup_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:40:24.900757+00:00
-- url     : https://prove2.me/submissions/4ae59cac-6009-4731-9083-a51da79c877f

import Mathlib

set_option autoImplicit false
theorem solution {G : Type*} [Group G] [Finite G] (H : Subgroup G) (hH : Nat.card G < 2 * Nat.card H) :
    H = ⊤ := by
  by_contra hn
  have hi := Subgroup.one_lt_index_of_ne_top hn
  have hh := Nat.mul_le_mul_right (Nat.card H) (show 2 ≤ H.index by omega)
  rw [H.index_mul_card] at hh
  omega
