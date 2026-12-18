-- Prove2me | solution 1 for KIIDEdgeMatch.claim_3_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:15:38.145229+00:00
-- url     : https://prove2.me/submissions/c74daeb0-9461-462e-83b4-dac7cd8b9fc5

import Mathlib

open Classical

theorem solution (ℓ : ℕ) (d : Fin ℓ → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ∑ i, (1 - Real.exp (-d i)) ≤ (ℓ : ℝ) * (1 - Real.exp (-((1 / (ℓ : ℝ)) * ∑ i, d i))) := by
  by_cases h : ℓ = 0
  · subst ℓ; simp
  have hpos : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero h
  have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin ℓ => 1/(ℓ:ℝ))
    (p := fun i => -d i) (fun _ _ => by positivity)
    (by simp [hpos.ne']) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum, Finset.sum_neg_distrib, mul_neg] at hj
  simp only [one_div, inv_mul_eq_div] at hj
  have hs := (le_div_iff₀ hpos).mp hj
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [one_div, inv_mul_eq_div]
  linarith
