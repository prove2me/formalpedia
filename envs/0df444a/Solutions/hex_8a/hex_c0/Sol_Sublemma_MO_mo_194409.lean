-- Prove2me | solution 1 for Sublemma.MO.mo_194409
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:59:13.173645+00:00
-- url     : https://prove2.me/submissions/2c465e7d-8ea3-4ddf-8ec0-c969875160e8

import Mathlib

set_option autoImplicit false

namespace OMA.P194409

theorem conj_eq (w : ℂ) (k : ℕ) (hk : k ≠ 0) (h : w ^ k = 1) : (starRingEnd ℂ) w = w⁻¹ := by
  have hn : ‖w‖ = 1 := by
    have : ‖w‖ ^ k = 1 := by rw [← norm_pow, h]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hk).1 this
  have hw : w ≠ 0 := by intro h0; rw [h0] at hn; simp at hn
  have := Complex.mul_conj w
  rw [Complex.normSq_eq_norm_sq, hn] at this
  field_simp
  simpa [mul_comm] using this

theorem sq_norm_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) z * z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

theorem seven (w : ℂ) (h : w ^ 7 = 1) : ∃ n : ℕ, ‖w ^ 3 + w + 1‖ ^ 2 = (n : ℝ) := by
  by_cases h1 : w = 1
  · subst h1; exact ⟨9, by norm_num⟩
  · have hs : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 = 0 := by
      have : (w - 1) * (1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6) = 0 := by
        linear_combination h
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd (sub_eq_zero.1 h0) h1
      · exact h0
    refine ⟨2, ?_⟩
    have hw : w ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
    have key := sq_norm_eq (w ^ 3 + w + 1)
    rw [map_add, map_add, map_pow, map_one, conj_eq w 7 (by norm_num) h] at key
    have i3 : w⁻¹ ^ 3 = w ^ 4 := by
      rw [inv_pow]; exact (inv_eq_of_mul_eq_one_right (by linear_combination h : w ^ 3 * w ^ 4 = 1))
    have i1 : w⁻¹ = w ^ 6 := inv_eq_of_mul_eq_one_right (by linear_combination h : w * w ^ 6 = 1)
    rw [i3, i1] at key
    have : ((‖w ^ 3 + w + 1‖ ^ 2 : ℝ) : ℂ) = 2 := by
      rw [key]
      linear_combination (2 + w ^ 2) * h + hs
    exact_mod_cast this

theorem thirteen (w : ℂ) (h : w ^ 13 = 1) : ∃ n : ℕ, ‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 = (n : ℝ) := by
  by_cases h1 : w = 1
  · subst h1; exact ⟨16, by norm_num⟩
  · have hs : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 + w ^ 7 + w ^ 8 + w ^ 9 + w ^ 10
        + w ^ 11 + w ^ 12 = 0 := by
      have : (w - 1) * (1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 + w ^ 7 + w ^ 8 + w ^ 9
          + w ^ 10 + w ^ 11 + w ^ 12) = 0 := by
        linear_combination h
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd (sub_eq_zero.1 h0) h1
      · exact h0
    refine ⟨3, ?_⟩
    have hw : w ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
    have key := sq_norm_eq (w ^ 6 + w ^ 5 + w ^ 2 + 1)
    rw [map_add, map_add, map_add, map_pow, map_pow, map_pow, map_one,
      conj_eq w 13 (by norm_num) h] at key
    have i6 : w⁻¹ ^ 6 = w ^ 7 := by
      rw [inv_pow]; exact (inv_eq_of_mul_eq_one_right (by linear_combination h : w ^ 6 * w ^ 7 = 1))
    have i5 : w⁻¹ ^ 5 = w ^ 8 := by
      rw [inv_pow]; exact (inv_eq_of_mul_eq_one_right (by linear_combination h : w ^ 5 * w ^ 8 = 1))
    have i2 : w⁻¹ ^ 2 = w ^ 11 := by
      rw [inv_pow]; exact (inv_eq_of_mul_eq_one_right (by linear_combination h : w ^ 2 * w ^ 11 = 1))
    rw [i6, i5, i2] at key
    have : ((‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 : ℝ) : ℂ) = 3 := by
      rw [key]
      linear_combination (3 + w + w ^ 4 + w ^ 3) * h + hs
    exact_mod_cast this

end OMA.P194409

open OMA.P194409 in
theorem solution :
    (∀ w : ℂ, w ^ 7 = 1 → ∃ n : ℕ, ‖w ^ 3 + w + 1‖ ^ 2 = (n : ℝ)) ∧
    (∀ w : ℂ, w ^ 13 = 1 → ∃ n : ℕ, ‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 = (n : ℝ)) := ⟨fun w h => seven w h, fun w h => thirteen w h⟩
