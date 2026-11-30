-- Prove2me | solution 1 for LefebvreVariations.brocard_succ_prime_is_wilson
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-28T00:22:58.951726+00:00
-- url     : https://prove2.me/submissions/02a1cacc-670f-40a9-9877-fc9fe348dc84

import Mathlib.NumberTheory.Wilson

theorem solution (n m : ℕ) (h : n.factorial + 1 = m ^ 2)
    (hp : (n + 1).Prime) : (n + 1) ^ 2 ∣ n.factorial + 1 := by
  haveI : Fact (n + 1).Prime := ⟨hp⟩
  have hf : (n + 1) ∣ n.factorial + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    have hw := ZMod.wilsons_lemma (n + 1)
    rw [Nat.add_sub_cancel] at hw
    rw [hw, neg_add_cancel]
  rw [h] at hf ⊢
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hf) 2
