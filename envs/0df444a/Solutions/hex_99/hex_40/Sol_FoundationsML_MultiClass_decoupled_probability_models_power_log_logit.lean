-- Prove2me | solution 1 for FoundationsML.MultiClass.decoupled_probability_models_power_log_logit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:13.288458+00:00
-- url     : https://prove2.me/submissions/3b0c6418-269a-45e9-bee2-97dff2fc2af4

import Mathlib

open Real

theorem solution :
    (∀ α r : ℝ, 0 < α → α < 1 → 0 < r →
      (∀ x : ℝ, 0 ≤ x → -r * (r ^ (1 / (1 - α))) ^ α / α + r ^ (1 / (1 - α)) ≤ -r * x ^ α / α + x) ∧
      (∀ x : ℝ, 0 ≤ x → x ≠ r ^ (1 / (1 - α)) →
        -r * (r ^ (1 / (1 - α))) ^ α / α + r ^ (1 / (1 - α)) < -r * x ^ α / α + x) ∧
      r = (r ^ (1 / (1 - α))) ^ (1 - α)) ∧
    ¬ (∀ α r : ℝ, 0 < α → α < 1 → 0 < r → r = (r ^ (1 / (1 - α))) ^ (1 / (1 - α))) ∧
    (∀ r : ℝ, 0 < r → ∀ x : ℝ, 0 < x → -r * Real.log r + r ≤ -r * Real.log x + x) ∧
    (∀ r : ℝ, 0 < r → r < 1 →
      (∀ x : ℝ, -r * Real.log (r / (1 - r)) + Real.log (1 + Real.exp (Real.log (r / (1 - r)))) ≤
        -r * x + Real.log (1 + Real.exp x)) ∧
      r = 1 / (1 + Real.exp (-Real.log (r / (1 - r))))) := by
  refine ⟨fun α r hα hα1 hr => ?_, ?_, fun r hr x hx => ?_, fun r hr hr1 => ?_⟩
  · set xs := r ^ (1 / (1 - α)) with hxs
    have hxs0 : 0 < xs := rpow_pos_of_pos hr _
    have h1α : 0 < 1 - α := by linarith
    -- r * xs^(α-1) = 1
    have hkey : r * xs ^ α = xs := by
      have : xs ^ α = xs * r⁻¹ := by
        have e : xs ^ α = xs ^ ((1 : ℝ) + (α - 1)) := by ring_nf
        rw [e, rpow_add hxs0, rpow_one, hxs, ← rpow_mul hr.le]
        have : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
        rw [this, rpow_neg_one]
      rw [this]; field_simp
    have hbern : ∀ x, 0 ≤ x → x ^ α ≤ xs ^ α * (1 + α * (x / xs - 1)) := by
      intro x hx
      have hs : -1 ≤ x / xs - 1 := by have := div_nonneg hx hxs0.le; linarith
      have hb := rpow_one_add_le_one_add_mul_self hs hα.le hα1.le
      have e : x = xs * (1 + (x / xs - 1)) := by field_simp; ring
      calc x ^ α = (xs * (1 + (x / xs - 1))) ^ α := by rw [← e]
        _ = xs ^ α * (1 + (x / xs - 1)) ^ α := mul_rpow hxs0.le (by linarith)
        _ ≤ xs ^ α * (1 + α * (x / xs - 1)) :=
          mul_le_mul_of_nonneg_left hb (rpow_nonneg hxs0.le _)
    have hbern' : ∀ x, 0 ≤ x → x ≠ xs → x ^ α < xs ^ α * (1 + α * (x / xs - 1)) := by
      intro x hx hne
      have hs : -1 ≤ x / xs - 1 := by have := div_nonneg hx hxs0.le; linarith
      have hs0 : x / xs - 1 ≠ 0 := by
        intro h; apply hne; field_simp at h; linarith
      have hb := rpow_one_add_lt_one_add_mul_self hs hs0 hα hα1
      have e : x = xs * (1 + (x / xs - 1)) := by field_simp; ring
      calc x ^ α = (xs * (1 + (x / xs - 1))) ^ α := by rw [← e]
        _ = xs ^ α * (1 + (x / xs - 1)) ^ α := mul_rpow hxs0.le (by linarith)
        _ < xs ^ α * (1 + α * (x / xs - 1)) :=
          mul_lt_mul_of_pos_left hb (rpow_pos_of_pos hxs0 _)
    -- f(x) - f(xs) via the tangent bound
    have hconv : ∀ x, 0 ≤ x → ∀ y, y ≤ xs ^ α * (1 + α * (x / xs - 1)) →
        -r * (xs ^ α) / α + xs ≤ -r * y / α + x := by
      intro x hx y hy
      have h2 : r * y ≤ r * (xs ^ α * (1 + α * (x / xs - 1))) := mul_le_mul_of_nonneg_left hy hr.le
      have h3 : r * (xs ^ α * (1 + α * (x / xs - 1))) = r * xs ^ α + α * (x - xs) := by
        have : r * (xs ^ α * (1 + α * (x / xs - 1))) = r * xs ^ α + α * (r * xs ^ α) * (x / xs - 1) := by ring
        rw [this, hkey]; field_simp
      rw [← sub_nonneg]
      have : -r * y / α + x - (-r * xs ^ α / α + xs) = ((r * xs ^ α + α * (x - xs)) - r * y) / α := by
        field_simp; ring
      rw [this]
      exact div_nonneg (by linarith) hα.le
    refine ⟨fun x hx => hconv x hx _ (hbern x hx), fun x hx hne => ?_, ?_⟩
    · have hlt := hbern' x hx hne
      have hle := hconv x hx _ hlt.le
      rcases hle.lt_or_eq with h | h
      · exact h
      · exfalso
        have h2 : r * x ^ α < r * (xs ^ α * (1 + α * (x / xs - 1))) := mul_lt_mul_of_pos_left hlt hr
        have h3 : r * (xs ^ α * (1 + α * (x / xs - 1))) = r * xs ^ α + α * (x - xs) := by
          have : r * (xs ^ α * (1 + α * (x / xs - 1))) = r * xs ^ α + α * (r * xs ^ α) * (x / xs - 1) := by ring
          rw [this, hkey]; field_simp
        have : -r * xs ^ α / α + xs - (-r * x ^ α / α + x) = (r * x ^ α - (r * xs ^ α + α * (x - xs))) / α := by
          field_simp; ring
        have h5 : (r * x ^ α - (r * xs ^ α + α * (x - xs))) / α < 0 := div_neg_of_neg_of_pos (by linarith) hα
        linarith
    · rw [hxs, ← rpow_mul hr.le]
      have : 1 / (1 - α) * (1 - α) = 1 := by field_simp
      rw [this, rpow_one]
  · intro h
    have := h (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    have e : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
    rw [e, rpow_two, rpow_two] at this
    norm_num at this
  · have hl := Real.log_le_sub_one_of_pos (div_pos hx hr)
    rw [Real.log_div hx.ne' hr.ne'] at hl
    have : r * (Real.log x - Real.log r) ≤ r * (x / r - 1) := mul_le_mul_of_nonneg_left hl hr.le
    have e : r * (x / r - 1) = x - r := by field_simp
    nlinarith
  · have h1r : 0 < 1 - r := by linarith
    set xs := Real.log (r / (1 - r)) with hxs
    have hexs : Real.exp xs = r / (1 - r) := Real.exp_log (div_pos hr h1r)
    have hexsn : Real.exp (-xs) = (1 - r) / r := by
      rw [Real.exp_neg, hexs, inv_div]
    refine ⟨fun x => ?_, ?_⟩
    · -- weighted AM-GM
      set p2 := Real.exp x * (1 - r) / r
      have hp2 : 0 < p2 := by positivity
      have hamgm := Real.geom_mean_le_arith_mean2_weighted h1r.le hr.le zero_le_one hp2.le
        (by ring : (1 - r) + r = 1)
      rw [one_rpow, one_mul, mul_one] at hamgm
      have hp2r : p2 ^ r = Real.exp (r * (x - xs)) := by
        rw [rpow_def_of_pos hp2]
        congr 1
        have : Real.log p2 = x - xs := by
          simp only [p2, xs]
          rw [Real.log_div (by positivity) hr.ne', Real.log_mul (Real.exp_pos x).ne' h1r.ne',
            Real.log_exp, Real.log_div hr.ne' h1r.ne']
          ring
        rw [this]; ring
      rw [hp2r] at hamgm
      have hsum : 1 - r + r * p2 = (1 - r) * (1 + Real.exp x) := by
        simp only [p2]; field_simp
      rw [hsum] at hamgm
      have hlog := Real.log_le_log (Real.exp_pos _) hamgm
      rw [Real.log_exp, Real.log_mul h1r.ne' (by positivity)] at hlog
      have h1e : 1 + Real.exp xs = 1 / (1 - r) := by rw [hexs]; field_simp; ring
      rw [h1e, Real.log_div one_ne_zero h1r.ne', Real.log_one]
      nlinarith
    · rw [hexsn]; field_simp; ring
