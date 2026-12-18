-- Prove2me | solution 1 for ProperEqExtensive.L55.max_gate_lcp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:37.332991+00:00
-- url     : https://prove2.me/submissions/961d1b98-780b-40f4-8146-ee7f5e966b1e

import Mathlib

namespace ProperEqExtensive
namespace LCPG

theorem lcpg_max (a b c : ℝ) : a = max b c ↔ (b ≤ a ∧ c ≤ a ∧ (a - b) * (a - c) = 0) := by
  constructor
  · rintro rfl
    refine ⟨le_max_left _ _, le_max_right _ _, ?_⟩
    rcases le_total b c with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  · rintro ⟨h1, h2, h3⟩
    rcases mul_eq_zero.1 h3 with h | h
    · have : a = b := by linarith
      subst this
      exact (max_eq_left h2).symm
    · have : a = c := by linarith
      subst this
      exact (max_eq_right h1).symm

theorem lcpg_cond (x y ε du : ℝ) :
    max (x - ε * y) 0 * max du 0 = 0 ↔ (0 < du → x ≤ ε * y) := by
  constructor
  · intro h hdu
    rcases mul_eq_zero.1 h with h1 | h1
    · have := le_max_left (x - ε * y) 0
      linarith
    · have := le_max_left du 0
      linarith
  · intro h
    by_cases hdu : 0 < du
    · have := h hdu
      rw [max_eq_right (by linarith : x - ε * y ≤ 0)]; ring
    · rw [max_eq_right (not_lt.1 hdu)]; ring

end LCPG
end ProperEqExtensive

theorem solution (a b c : ℝ) : a = max b c ↔ (b ≤ a ∧ c ≤ a ∧ (a - b) * (a - c) = 0) :=
  ProperEqExtensive.LCPG.lcpg_max a b c
