-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.loads_sum_parts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:14:36.00313+00:00
-- url     : https://prove2.me/submissions/443c05a5-2639-4e10-be6e-53e8571c5e81

import Mathlib
set_option autoImplicit false
theorem solution (L : ℕ) (part : Fin L → Finset ℤ) (A B Cs : Finset ℤ) (p r : ℤ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hunion : Finset.univ.biUnion part = A) :
    ∑ i, ((part i ×ˢ B).filter (fun x => x.1 + x.2 ∉ Cs ∧ (x.1 + x.2) % p = r)).card =
      ((A ×ˢ B).filter (fun x => x.1 + x.2 ∉ Cs ∧ (x.1 + x.2) % p = r)).card := by
  have hAB : A ×ˢ B = Finset.univ.biUnion (fun i => part i ×ˢ B) := by
    ext x
    simp only [Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and, ← hunion]
    constructor
    · rintro ⟨⟨i, hi⟩, hb⟩
      exact ⟨i, hi, hb⟩
    · rintro ⟨i, hi, hb⟩
      exact ⟨⟨i, hi⟩, hb⟩
  rw [hAB, Finset.filter_biUnion, Finset.card_biUnion]
  intro i _ j _ hij
  exact Finset.disjoint_filter_filter
    (Finset.disjoint_product.mpr (Or.inl (hdisj i j hij)))
