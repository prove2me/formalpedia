-- Prove2me | solution 1 for LefebvreLemmas.alg_odd_order_unique_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:41:31.199479+00:00
-- url     : https://prove2.me/submissions/c0fd47ef-447e-4a04-a231-ed404b5d5809

import Mathlib

set_option autoImplicit false
theorem solution {G : Type*} [Group G] [Fintype G] (hG : Odd (Fintype.card G)) (g : G) :
    ∃! h : G, h ^ 2 = g := by
  have hc : (Nat.card G).Coprime 2 := Nat.coprime_two_right.mpr (by simpa using hG)
  let e : G ≃ G := powCoprime hc
  refine ⟨e.symm g, e.apply_symm_apply g, ?_⟩
  intro y hy
  exact e.injective (hy.trans (e.apply_symm_apply g).symm)
