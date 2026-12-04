-- Prove2me | solution 1 for LefebvreLemmas.alg_index_two_contains_odd_order
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:42:09.644581+00:00
-- url     : https://prove2.me/submissions/b8f1b530-ae02-455d-a66f-c1c23716e792

import Mathlib

set_option autoImplicit false

theorem solution {G : Type*} [Group G] (H : Subgroup G) (hH : H.index = 2) (g : G)
    (hg : Odd (orderOf g)) : g ∈ H := by
  by_contra hgH
  obtain ⟨j, hj⟩ := hg
  have h1 : g ^ (2 * j) ∈ H := by
    rw [pow_mul]; exact H.pow_mem (Subgroup.sq_mem_of_index_two hH g) j
  have h2 : g ^ (2 * j + 1) ∉ H := by
    rw [pow_succ]
    intro hm
    exact hgH (by simpa using H.mul_mem (H.inv_mem h1) hm)
  rw [← hj, pow_orderOf_eq_one] at h2
  exact h2 H.one_mem
