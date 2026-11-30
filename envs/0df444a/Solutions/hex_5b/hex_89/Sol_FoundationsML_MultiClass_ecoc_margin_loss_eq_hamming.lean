-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_margin_loss_eq_hamming
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:04:23.343547+00:00
-- url     : https://prove2.me/submissions/c0ca33ce-ff78-4b47-a2ff-d486f932d1d5

import Mathlib

theorem solution {k c : ℕ} (M : Fin k → Fin c → ℝ) (w : Fin c → ℝ)
    (hM : ∀ l j, M l j = 1 ∨ M l j = -1) (hw : ∀ j, w j = 1 ∨ w j = -1) (l : Fin k) :
    ∑ j, (1 - Real.sign (M l j * w j)) / 2 = (hammingDist (M l) w : ℝ) := by
  unfold hammingDist
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases hM l j with h1 | h1 <;> rcases hw j with h2 | h2 <;>
    simp [h1, h2, Real.sign_of_pos, Real.sign_of_neg] <;> norm_num
