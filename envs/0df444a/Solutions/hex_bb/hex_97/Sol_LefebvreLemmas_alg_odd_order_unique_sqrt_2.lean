-- Prove2me | solution 2 for LefebvreLemmas.alg_odd_order_unique_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:43:10.300507+00:00
-- url     : https://prove2.me/submissions/702c2010-30aa-4f57-8015-7400d2447373

import Mathlib

set_option autoImplicit false

theorem solution {G : Type*} [Group G] [Fintype G] (hG : Odd (Fintype.card G)) (g : G) :
    ∃! h : G, h ^ 2 = g := by
  obtain ⟨k, hk⟩ := hG
  have key : ∀ x : G, (x ^ 2) ^ (k + 1) = x := fun x => by
    rw [← pow_mul, show 2 * (k + 1) = Fintype.card G + 1 by omega, pow_succ, pow_card_eq_one,
      one_mul]
  refine ⟨g ^ (k + 1), ?_, fun y (hy : y ^ 2 = g) => ?_⟩
  · show (g ^ (k + 1)) ^ 2 = g
    rw [← pow_mul, mul_comm, pow_mul, key]
  · rw [← hy, key]
