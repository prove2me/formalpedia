-- Prove2me | solution 2 for mo_107981
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-18T13:55:35.197983+00:00
-- url     : https://prove2.me/submissions/29293380-3ee4-4f10-9725-d18a51d34c77

import Mathlib

/-!
# The two algebraic roots of the hitting-time equation

This verifies both displayed formulas in the question as real solutions of
G = ps + qs G² when qs > 0 and the discriminant is nonnegative. It also
establishes their order. It does not give a probabilistic interpretation of
the larger root.

Source: https://mathoverflow.net/questions/107981
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

private lemma mo107981_aux (p q s e y : ℝ) (hqs : q*s ≠ 0) (hy : 2*q*s*y = 1 - e)
    (he : e^2 = 1-4*p*q*s^2) : y = p*s + q*s*y^2 := by
  have h2 : 2*q*s ≠ 0 := by
    have : 2*q*s = 2*(q*s) := by ring
    rw [this]
    exact mul_ne_zero two_ne_zero hqs
  apply mul_left_cancel₀ h2
  linear_combination (1 - (2*q*s*y + 1 - e)/2) * hy - (1/2) * he

theorem solution : ∀ p q s : ℝ, 0 < q*s → 0 ≤ 1-4*p*q*s^2 →
  let d := Real.sqrt (1-4*p*q*s^2)
  let lo := (1-d)/(2*q*s)
  let hi := (1+d)/(2*q*s)
  lo = p*s + q*s*lo^2 ∧ hi = p*s + q*s*hi^2 ∧ lo ≤ hi := by
  intro p q s hqs hd d lo hi
  have hd2 : d^2 = 1-4*p*q*s^2 := Real.sq_sqrt hd
  have hdn : 0 ≤ d := Real.sqrt_nonneg _
  have hq : q ≠ 0 := by
    intro h; rw [h] at hqs; simp at hqs
  have hs : s ≠ 0 := by
    intro h; rw [h] at hqs; simp at hqs
  have hqs' : q*s ≠ 0 := mul_ne_zero hq hs
  have hlo : 2*q*s*lo = 1 - d := by
    simp only [lo]
    field_simp
  have hhi : 2*q*s*hi = 1 - (-d) := by
    simp only [hi]
    field_simp
    ring
  refine ⟨mo107981_aux p q s d lo hqs' hlo hd2,
    mo107981_aux p q s (-d) hi hqs' hhi (by rw [neg_sq]; exact hd2), ?_⟩
  have h2 : 0 < 2*q*s := by nlinarith
  simp only [lo, hi]
  rw [div_le_div_iff_of_pos_right h2]
  linarith
