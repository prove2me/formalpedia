-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.balanced_part_sizes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:56:51.949535+00:00
-- url     : https://prove2.me/submissions/5306bd06-b864-4df5-b213-244991ffb7be

import Mathlib
set_option autoImplicit false
theorem solution (L m : ℕ) (part : Fin L → Finset ℤ) (A B : Finset ℤ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hunion : Finset.univ.biUnion part = A) (hsize : ∀ i, (part i).card = m) :
    L * m = A.card ∧ ∀ i, L * (part i ×ˢ B).card = A.card * B.card := by
  have hLm : L * m = A.card := by
    rw [← hunion, Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)]
    simp [hsize]
  refine ⟨hLm, fun i => ?_⟩
  rw [Finset.card_product, hsize, ← hLm]
  ring
