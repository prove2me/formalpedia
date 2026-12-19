-- Prove2me | solution 1 for AutobidInapprox.thm49_ratio_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:27:22.961036+00:00
-- url     : https://prove2.me/submissions/b4e2d40d-cf3f-4ec3-956a-40f1ea685db0

import Mathlib

theorem solution (c ε' : ℝ) (hc : 0 < c) (hε' : 0 < ε') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε α δ s : ℝ, ∀ T : ℕ, 0 < ε → ε < ε₀ → 0 ≤ α → α < ε₀ → 0 ≤ δ →
      δ < ε₀ → 1 / ε₀ < T → 1 + c * s = (1 + ε) / (1 - ε ^ 2) →
      2 * Real.exp 1 / (2 * Real.exp 1 - 1) - ε' <
        2 / (1 + (1 - 1 / Real.exp 1 + δ) + (4 * ε + ε * (1 + ε) + 2 * ε / (c * (1 - ε)) + α +
          1 / (T : ℝ) + s + 3 * ε * (1 + s))) := by
  have hB0 : 0 < 11 + 9 / c := by positivity
  refine ⟨min (1 / 2) (ε' / (2 * (11 + 9 / c + 1))), by positivity, ?_⟩
  intro ε α δ s T hε hεε hα hαε hδ hδε hT hcs
  set e0 := min (1 / 2) (ε' / (2 * (11 + 9 / c + 1))) with he0
  have he0p : 0 < e0 := by positivity
  have hε2 : ε < 1 / 2 := lt_of_lt_of_le hεε (min_le_left _ _)
  have he0B : e0 * (11 + 9 / c + 1) ≤ ε' / 2 := by
    have h := min_le_right (1 / 2 : ℝ) (ε' / (2 * (11 + 9 / c + 1)))
    rw [← he0] at h
    calc e0 * (11 + 9 / c + 1) ≤ ε' / (2 * (11 + 9 / c + 1)) * (11 + 9 / c + 1) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = ε' / 2 := by field_simp
  have hTpos : (0 : ℝ) < T := lt_trans (by positivity) hT
  have hTi : 1 / (T : ℝ) < e0 := (one_div_lt hTpos he0p).mpr hT
  have hTi0 : 0 ≤ 1 / (T : ℝ) := by positivity
  -- solve for s
  have h1e : (0 : ℝ) < 1 - ε := by linarith
  have h2 : (1 + c * s) * (1 - ε ^ 2) = 1 + ε := by
    have hne : (1 - ε ^ 2) ≠ 0 := by nlinarith
    rw [hcs]; field_simp
  have h3 : ((1 + c * s) * (1 - ε) - 1) * (1 + ε) = 0 := by linear_combination h2
  have h4 : (1 + c * s) * (1 - ε) - 1 = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · linarith
  have hs : s = ε / (c * (1 - ε)) := by
    rw [eq_div_iff (by positivity)]; linear_combination h4
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs2 : s ≤ 2 * (ε / c) := by
    rw [hs, div_le_iff₀ (by positivity)]
    have : 2 * (ε / c) * (c * (1 - ε)) = 2 * ε * (1 - ε) := by field_simp
    rw [this]; nlinarith
  have hterm : 2 * ε / (c * (1 - ε)) = 2 * s := by rw [hs]; ring
  have hεs : ε * s ≤ (1 / 2) * s := mul_le_mul_of_nonneg_right hε2.le hs0
  have hw : ε / c < e0 / c := div_lt_div_of_pos_right hεε hc
  have hw0 : 0 ≤ ε / c := by positivity
  have hεε2 : ε * ε ≤ ε := by nlinarith
  -- total error
  set x := δ + (4 * ε + ε * (1 + ε) + 2 * ε / (c * (1 - ε)) + α + 1 / (T : ℝ) + s +
    3 * ε * (1 + s)) with hx
  have hx' : x = δ + 5 * ε + ε * ε + 3 * s + α + 1 / (T : ℝ) + 3 * ε + 3 * (ε * s) := by
    rw [hx, hterm]; ring
  have hεs0 : 0 ≤ ε * s := mul_nonneg hε.le hs0
  have hεε0 : 0 ≤ ε * ε := mul_nonneg hε.le hε.le
  have hx0 : 0 ≤ x := by rw [hx']; linarith
  have hxB : x < e0 * (11 + 9 / c + 1) := by
    have he9 : e0 * (11 + 9 / c + 1) = 12 * e0 + 9 * (e0 / c) := by ring
    rw [he9, hx']
    linarith
  have hxe : 2 * x < ε' := by linarith
  -- the limit constant
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hie : 1 / Real.exp 1 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) he2
  have hie0 : 0 < 1 / Real.exp 1 := by positivity
  set A := 1 + (1 - 1 / Real.exp 1) with hA
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hr : 2 * Real.exp 1 / (2 * Real.exp 1 - 1) = 2 / A := by
    rw [hA, div_eq_div_iff (by linarith) (by linarith)]
    field_simp
    ring
  have hden : 1 + (1 - 1 / Real.exp 1 + δ) + (4 * ε + ε * (1 + ε) + 2 * ε / (c * (1 - ε)) + α +
      1 / (T : ℝ) + s + 3 * ε * (1 + s)) = A + x := by rw [hA, hx]; ring
  rw [hr, hden]
  have hA0 : 0 < A := by linarith
  set a := 1 / A with ha
  have haA : a * A = 1 := by rw [ha]; field_simp
  have ha1 : a ≤ 1 := by rw [ha, div_le_one hA0]; exact hA1
  have ha0 : 0 < a := by positivity
  have h2A : 2 / A = 2 * a := by rw [ha]; ring
  have key : 2 * a - 2 * x ≤ 2 / (A + x) := by
    rw [le_div_iff₀ (by linarith)]
    have hexp : (2 * a - 2 * x) * (A + x) = 2 - 2 * (x * (A - a)) - 2 * (x * x) := by
      linear_combination 2 * haA
    have h1 := mul_nonneg hx0 (by linarith : (0:ℝ) ≤ A - a)
    have h2 := mul_nonneg hx0 hx0
    rw [hexp]; linarith
  rw [h2A]; linarith
