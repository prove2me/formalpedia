-- Prove2me | solution 1 for Kakeya.abs_sin_pi_div_lower
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:47:44.201607+00:00
-- url     : https://prove2.me/submissions/0539e1c8-c46a-445d-a366-86f4c2783792

import Mathlib

open MeasureTheory Set

namespace Kakeya




end Kakeya


open MeasureTheory Set

open Kakeya


lemma solution {N : ℕ} (hN : 0 < N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ N) :
    2 * min x (N - x) / N ≤ Real.sin (Real.pi * x / N) := by
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases h : 2 * x ≤ N
  · rw [min_eq_left (by linarith)]
    have h1 : 0 ≤ Real.pi * x / N := by positivity
    have h2 : Real.pi * x / N ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hN']; nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin h1 h2
    have he : 2 / Real.pi * (Real.pi * x / N) = 2 * x / N := by
      field_simp
    linarith [hsin, he.le, he.ge]
  · rw [not_le] at h
    rw [min_eq_right (by linarith)]
    have hy0 : 0 ≤ Real.pi * (N - x) / N := by positivity
    have hy1 : Real.pi * (N - x) / N ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hN']; nlinarith [Real.pi_pos, h]
    have hsin := Real.mul_le_sin hy0 hy1
    have heq : Real.sin (Real.pi * x / N) = Real.sin (Real.pi * (N - x) / N) := by
      have harg : Real.pi * x / N = Real.pi - Real.pi * (N - x) / N := by
        field_simp; ring
      rw [harg, Real.sin_pi_sub]
    rw [heq]
    have he : 2 / Real.pi * (Real.pi * (N - x) / N) = 2 * (N - x) / N := by field_simp
    linarith [hsin, he.le, he.ge]
