-- Prove2me | solution 1 for LefebvreLemmas.ineq_card_le_sum_of_prod_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:45:13.987504+00:00
-- url     : https://prove2.me/submissions/964f0f59-662b-4120-b8b1-2a5fdc2d5c2c

import Mathlib

set_option autoImplicit false

universe u

theorem solution {ι : Type u} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 < x i)
    (hprod : ∏ i ∈ s, x i = 1) : (s.card : ℝ) ≤ ∑ i ∈ s, x i := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast h.card_pos
  have hw : 0 < ∑ i ∈ s, (1 : ℝ) := by simpa using hcard
  have := Real.geom_mean_le_arith_mean s (fun _ => (1 : ℝ)) x (fun _ _ => zero_le_one) hw
    (fun i hi => (hx i hi).le)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hprod,
    Real.one_rpow] at this
  rw [le_div_iff₀ hcard, one_mul] at this
  exact this
