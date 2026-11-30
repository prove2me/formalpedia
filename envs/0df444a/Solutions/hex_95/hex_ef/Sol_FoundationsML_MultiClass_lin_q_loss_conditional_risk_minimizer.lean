-- Prove2me | solution 1 for FoundationsML.MultiClass.lin_q_loss_conditional_risk_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:37:20.573037+00:00
-- url     : https://prove2.me/submissions/fe9571a9-1367-409e-b4ea-b33278aa1a3f

import Mathlib

theorem solution (q : ℝ) (hq : 1 < q) :
    let R : ℝ → ℝ := fun p =>
      (p ^ (1 / (q - 1)) - (1 - p) ^ (1 / (q - 1))) / (p ^ (1 / (q - 1)) + (1 - p) ^ (1 / (q - 1)))
    -- `R p` minimizes the conditional risk `p |1 - f|^q + (1 - p) |-1 - f|^q`
    (∀ p : ℝ, 0 < p → p < 1 → ∀ g : ℝ,
      p * |1 - R p| ^ q + (1 - p) * |(-1) - R p| ^ q ≤ p * |1 - g| ^ q + (1 - p) * |(-1) - g| ^ q) ∧
    -- and is strictly increasing in `p`
    StrictMonoOn R (Set.Icc 0 1) := by
  intro R
  have hq1 : 0 < q - 1 := by linarith
  set r := 1 / (q - 1) with hr
  have hr0 : 0 < r := by positivity
  have hrq : r * (q - 1) = 1 := by rw [hr]; field_simp
  -- tangent-line inequality for `t ↦ |t|^q` at `x > 0`
  have htan : ∀ x y : ℝ, 0 < x → x ^ q + q * x ^ (q - 1) * (y - x) ≤ |y| ^ q := by
    intro x y hx
    have hxq : x ^ q = x * x ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [Real.rpow_add hx, Real.rpow_one]
    have hxq1 : 0 < x ^ (q - 1) := Real.rpow_pos_of_pos hx _
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      have hb := one_add_mul_self_le_rpow_one_add (s := y / x - 1)
        (by have : 0 ≤ y / x := div_nonneg hy hx.le; linarith) hq.le
      rw [show 1 + (y / x - 1) = y / x by ring, Real.div_rpow hy hx.le] at hb
      have hxqpos : 0 < x ^ q := Real.rpow_pos_of_pos hx _
      rw [le_div_iff₀ hxqpos] at hb
      have e : (1 + q * (y / x - 1)) * x ^ q = x ^ q + q * x ^ (q - 1) * (y - x) := by
        rw [hxq]; field_simp
      linarith
    · have h0 : 0 ≤ |y| ^ q := Real.rpow_nonneg (abs_nonneg y) _
      have : x ^ q + q * x ^ (q - 1) * (y - x) = x ^ (q - 1) * ((1 - q) * x + q * y) := by
        rw [hxq]; ring
      rw [this]
      have : (1 - q) * x + q * y < 0 := by nlinarith
      nlinarith
  refine ⟨fun p hp0 hp1 g => ?_, ?_⟩
  · set a := p ^ r with ha
    set b := (1 - p) ^ r with hb
    have ha0 : 0 < a := Real.rpow_pos_of_pos hp0 _
    have hb0 : 0 < b := Real.rpow_pos_of_pos (by linarith) _
    have hRp : R p = (a - b) / (a + b) := rfl
    rw [hRp]
    set f := (a - b) / (a + b) with hf
    have h1f : 1 - f = 2 * b / (a + b) := by rw [hf]; field_simp; ring
    have h1f' : 1 + f = 2 * a / (a + b) := by rw [hf]; field_simp; ring
    have hpos1 : 0 < 1 - f := by rw [h1f]; positivity
    have hpos2 : 0 < 1 + f := by rw [h1f']; positivity
    have haq : a ^ (q - 1) = p := by
      rw [ha, ← Real.rpow_mul hp0.le, hrq, Real.rpow_one]
    have hbq : b ^ (q - 1) = 1 - p := by
      rw [hb, ← Real.rpow_mul (by linarith), hrq, Real.rpow_one]
    have hfoc : p * (1 - f) ^ (q - 1) = (1 - p) * (1 + f) ^ (q - 1) := by
      rw [h1f, h1f', mul_comm 2 b, mul_comm 2 a, mul_div_assoc, mul_div_assoc,
        Real.mul_rpow hb0.le (by positivity), Real.mul_rpow ha0.le (by positivity), haq, hbq]
      ring
    have t1 := htan (1 - f) (1 - g) hpos1
    have t2 := htan (1 + f) (1 + g) hpos2
    rw [show |1 + g| = |(-1) - g| by rw [← abs_neg]; ring_nf] at t2
    rw [abs_of_pos hpos1, show (-1) - f = -(1 + f) by ring, abs_neg, abs_of_pos hpos2]
    have hp1' : 0 < 1 - p := by linarith
    have e : p * ((1 - f) ^ q + q * (1 - f) ^ (q - 1) * (1 - g - (1 - f))) +
        (1 - p) * ((1 + f) ^ q + q * (1 + f) ^ (q - 1) * (1 + g - (1 + f))) =
        p * (1 - f) ^ q + (1 - p) * (1 + f) ^ q +
          q * (g - f) * ((1 - p) * (1 + f) ^ (q - 1) - p * (1 - f) ^ (q - 1)) := by ring
    rw [hfoc, sub_self, mul_zero, add_zero] at e
    nlinarith [mul_le_mul_of_nonneg_left t1 hp0.le, mul_le_mul_of_nonneg_left t2 hp1'.le]
  · intro p hp p' hp' hlt
    obtain ⟨hp0, hp1⟩ := hp
    obtain ⟨hp0', hp1'⟩ := hp'
    have ha : p ^ r < p' ^ r := Real.rpow_lt_rpow hp0 hlt hr0
    have hb : (1 - p') ^ r < (1 - p) ^ r := Real.rpow_lt_rpow (by linarith) (by linarith) hr0
    have ha0 : 0 ≤ p ^ r := Real.rpow_nonneg hp0 _
    have hb0' : 0 ≤ (1 - p') ^ r := Real.rpow_nonneg (by linarith) _
    have hb0 : 0 < (1 - p) ^ r := Real.rpow_pos_of_pos (by linarith) _
    have ha0' : 0 < p' ^ r := lt_of_le_of_lt ha0 ha
    show (p ^ r - (1 - p) ^ r) / (p ^ r + (1 - p) ^ r) <
      (p' ^ r - (1 - p') ^ r) / (p' ^ r + (1 - p') ^ r)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have h1 : p ^ r * (1 - p') ^ r ≤ p' ^ r * (1 - p') ^ r :=
      mul_le_mul_of_nonneg_right ha.le hb0'
    have h2 : p' ^ r * (1 - p') ^ r < p' ^ r * (1 - p) ^ r := mul_lt_mul_of_pos_left hb ha0'
    nlinarith
