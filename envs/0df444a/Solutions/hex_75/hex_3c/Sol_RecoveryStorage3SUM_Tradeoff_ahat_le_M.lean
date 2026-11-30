-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.ahat_le_M
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:26:32.984798+00:00
-- url     : https://prove2.me/submissions/2b5eef45-0545-4e40-87d8-8d63f5bfe3a3

import Mathlib
set_option autoImplicit false
theorem solution (Ahat : Finset ℤ) (M : Finset (ℤ × ℤ))
    (hA : ∀ a ∈ Ahat, ∃ b : ℤ, (a, b) ∈ M) :
    Ahat ⊆ M.image Prod.fst ∧ Ahat.card ≤ M.card := by
  have hsub : Ahat ⊆ M.image Prod.fst := by
    intro a ha
    obtain ⟨b, hb⟩ := hA a ha
    exact Finset.mem_image.mpr ⟨(a, b), hb, rfl⟩
  exact ⟨hsub, (Finset.card_le_card hsub).trans Finset.card_image_le⟩
