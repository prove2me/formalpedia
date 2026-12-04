-- Prove2me | solution 1 for LefebvreLemmas.comb_card_subset_pairs_eq_three_pow
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:37:11.034331+00:00
-- url     : https://prove2.me/submissions/074f404a-bef0-4298-bfd8-0a78b0ffca6c

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) :
    (Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card = 3 ^ n := by
  have h1 : (Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card
      = ∑ B : Finset (Fin n), 2 ^ B.card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    have : Finset.univ.filter (fun A : Finset (Fin n) => A ⊆ B) = B.powerset := by
      ext A
      simp
    rw [this, Finset.card_powerset]
  rw [h1, ← Finset.powerset_univ, Finset.sum_powerset_apply_card, Finset.card_univ,
    Fintype.card_fin, show (3 : ℕ) = 2 + 1 from rfl, add_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_pow, mul_one, smul_eq_mul, mul_comm, Nat.cast_id]
