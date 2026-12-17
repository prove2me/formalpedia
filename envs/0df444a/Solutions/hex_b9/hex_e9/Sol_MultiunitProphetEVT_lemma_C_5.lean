-- Prove2me | solution 1 for MultiunitProphetEVT.lemma_C_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:10:12.850539+00:00
-- url     : https://prove2.me/submissions/8463a0a1-5415-4f97-b503-ded11767abe4

import Mathlib

namespace MultiunitProphetEVT
end MultiunitProphetEVT

open MultiunitProphetEVT

theorem solution (k : ℕ) (hk : 1 ≤ k) (γ : ℝ)
    (hγ : ∀ r ∈ Finset.Icc 1 k, ∀ m : ℕ, (r : ℝ) - γ ≠ -(m : ℝ)) :
    ∑ r ∈ Finset.Icc 1 k, Real.Gamma ((r : ℝ) - γ) / Real.Gamma r =
      Real.Gamma ((k : ℝ) + 1 - γ) / ((1 - γ) * Real.Gamma k) := by
  have h1 : (1 : ℝ) - γ ≠ 0 := by
    have := hγ 1 (by simp; omega) 0
    simpa using this
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.Gamma_one]
    rw [show (1 : ℝ) + 1 - γ = (1 - γ) + 1 by ring, Real.Gamma_add_one h1]
    field_simp
  | succ k hk ih =>
    have ih' := ih (fun r hr m => hγ r (by simp at hr ⊢; omega) m)
    rw [Finset.sum_Icc_succ_top (by omega), ih']
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hG : Real.Gamma (k : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by exact_mod_cast (show 0 < k by omega))).ne'
    have hs : (k : ℝ) + 1 - γ ≠ 0 := by
      have := hγ (k + 1) (by simp) 0
      push_cast at this; simpa using this
    push_cast
    rw [Real.Gamma_add_one hk0, show (k : ℝ) + 1 + 1 - γ = ((k : ℝ) + 1 - γ) + 1 by ring,
      Real.Gamma_add_one hs]
    field_simp
    ring
