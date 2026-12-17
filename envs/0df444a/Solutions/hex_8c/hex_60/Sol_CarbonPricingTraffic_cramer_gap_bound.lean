-- Prove2me | solution 1 for CarbonPricingTraffic.cramer_gap_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:40:42.598594+00:00
-- url     : https://prove2.me/submissions/919a0176-1348-4a6e-a2d4-f6bfe0b9a80d

import Mathlib


namespace CarbonPricingTraffic.Gap

theorem abs_det_le (η μ : ℕ) (A : Matrix (Fin η) (Fin η) ℤ) (hA : ∀ i j, |A i j| ≤ μ) :
    |(A.det : ℝ)| ≤ ((η : ℝ) * μ) ^ η := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := (μ : ℤ)) (fun i j => hA i j)
  simp only [Fintype.card_fin, AbsoluteValue.abs_apply, nsmul_eq_mul] at h
  have h' : |(A.det : ℝ)| ≤ (η.factorial : ℝ) * (μ : ℝ) ^ η := by
    have := (Int.cast_le (R := ℝ)).2 h
    rw [Int.cast_abs, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_natCast] at this
    exact this
  refine h'.trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow η) (by positivity)

/-- The Cramer-rule gap bound in the proof of Theorem 5.2. -/
theorem cramer_gap (η μ : ℕ) (Ap Bp Am Bm : Matrix (Fin η) (Fin η) ℤ)
    (hAp : ∀ i j, |Ap i j| ≤ μ) (hBp : ∀ i j, |Bp i j| ≤ μ)
    (hAm : ∀ i j, |Am i j| ≤ μ) (hBm : ∀ i j, |Bm i j| ≤ μ)
    (hBp0 : Bp.det ≠ 0) (hBm0 : Bm.det ≠ 0)
    (hlt : (Am.det : ℝ) / Bm.det < (Ap.det : ℝ) / Bp.det) :
    1 / ((η : ℝ) * μ) ^ (2 * η) ≤ (Ap.det : ℝ) / Bp.det - (Am.det : ℝ) / Bm.det := by
  set a : ℤ := Ap.det
  set b : ℤ := Bp.det
  set c : ℤ := Am.det
  set d : ℤ := Bm.det
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast hBp0
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast hBm0
  have heq : (a : ℝ) / b - (c : ℝ) / d = ((a * d - c * b : ℤ) : ℝ) / ((b * d : ℤ) : ℝ) := by
    push_cast; field_simp
  have hpos : 0 < (a : ℝ) / b - (c : ℝ) / d := by linarith
  have hbd : (0 : ℝ) < |((b * d : ℤ) : ℝ)| := by
    rw [abs_pos]; push_cast; exact mul_ne_zero hb hd
  have hnum : (1 : ℝ) ≤ |((a * d - c * b : ℤ) : ℝ)| := by
    have hne : a * d - c * b ≠ 0 := by
      intro h0; rw [heq, h0] at hpos; simp at hpos
    have : (1 : ℤ) ≤ |a * d - c * b| := Int.one_le_abs hne
    exact_mod_cast this
  have hval : (a : ℝ) / b - (c : ℝ) / d =
      |((a * d - c * b : ℤ) : ℝ)| / |((b * d : ℤ) : ℝ)| := by
    rw [← abs_div, ← heq, abs_of_pos hpos]
  have hden : |((b * d : ℤ) : ℝ)| ≤ ((η : ℝ) * μ) ^ (2 * η) := by
    push_cast
    rw [abs_mul, two_mul, pow_add]
    exact mul_le_mul (abs_det_le η μ Bp hBp) (abs_det_le η μ Bm hBm) (abs_nonneg _)
      (by positivity)
  rw [hval]
  calc 1 / ((η : ℝ) * μ) ^ (2 * η) ≤ 1 / |((b * d : ℤ) : ℝ)| :=
        one_div_le_one_div_of_le hbd hden
    _ ≤ |((a * d - c * b : ℤ) : ℝ)| / |((b * d : ℤ) : ℝ)| :=
        div_le_div_of_nonneg_right hnum hbd.le

end CarbonPricingTraffic.Gap

theorem solution (η μ : ℕ) (Ap Bp Am Bm : Matrix (Fin η) (Fin η) ℤ)
    (hAp : ∀ i j, |Ap i j| ≤ μ) (hBp : ∀ i j, |Bp i j| ≤ μ)
    (hAm : ∀ i j, |Am i j| ≤ μ) (hBm : ∀ i j, |Bm i j| ≤ μ)
    (hBp0 : Bp.det ≠ 0) (hBm0 : Bm.det ≠ 0)
    (hlt : (Am.det : ℝ) / Bm.det < (Ap.det : ℝ) / Bp.det) :
    1 / ((η : ℝ) * μ) ^ (2 * η) ≤ (Ap.det : ℝ) / Bp.det - (Am.det : ℝ) / Bm.det :=
  CarbonPricingTraffic.Gap.cramer_gap η μ Ap Bp Am Bm hAp hBp hAm hBm hBp0 hBm0 hlt
