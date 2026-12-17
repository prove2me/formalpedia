-- Prove2me | solution 1 for YeGoel2026.chain_cut
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:12:16.930026+00:00
-- url     : https://prove2.me/submissions/17c39b04-acea-406f-b78d-8bce8c237674

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib
namespace YeGoel2026

theorem _root_.solution {n : ℕ} (x μ : Fin n → ℝ) (hx : Monotone x)
    (hchain : ∀ a b : Fin n, (a : ℕ) + 1 < b → 1 < |x a - x b|)
    (i i₁ : Fin n) (hi : (i₁ : ℕ) = i + 1) (hsee : |x i - x i₁| ≤ 1) :
    cutTension x μ ((i : ℕ) + 1) = μ i * μ i₁ * (x i₁ - x i) := by
  unfold cutTension
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i₁]
  · have : x i ≤ x i₁ := hx (Fin.le_iff_val_le_val.mpr (by omega))
    rw [if_pos ⟨by omega, by omega, hsee⟩, abs_of_nonpos (by linarith)]; ring
  · intro k _ hk
    rw [if_neg]; rintro ⟨h1, h2, h3⟩
    have hk' : (i:ℕ) + 1 < k := by
      have : (k:ℕ) ≠ i₁ := fun h => hk (Fin.ext h)
      omega
    exact absurd h3 (not_le.mpr (hchain i k hk'))
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]; rintro ⟨h1, h2, h3⟩
    have hj' : (j:ℕ) + 1 < k := by
      have : (j:ℕ) ≠ i := fun h => hj (Fin.ext h)
      omega
    exact absurd h3 (not_le.mpr (hchain j k hj'))
  · intro h; exact absurd (Finset.mem_univ _) h

end YeGoel2026

