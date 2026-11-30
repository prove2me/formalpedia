-- Prove2me | solution 1 for FoundationsML.MultiClass.weston_watkins_hinge_not_consistent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:24:14.36208+00:00
-- url     : https://prove2.me/submissions/736e5892-bd2f-41a8-9660-59f1eb9dd023

import Mathlib

theorem solution (q₁ q₂ q₃ : ℝ) (h3 : 0 < q₃) (h32 : q₃ < q₂) (h21 : q₂ < q₁)
    (h1 : q₁ < q₂ + q₃) (h2 : 2 * q₃ < q₂) (hsum : q₁ + q₂ + q₃ = 1) :
    let φ : ℝ → ℝ := fun z => max 0 (1 - z)
    let W : ℝ → ℝ → ℝ → ℝ := fun f₁ f₂ f₃ =>
      q₁ * (φ (f₁ - f₁) + φ (f₁ - f₂) + φ (f₁ - f₃)) +
      q₂ * (φ (f₂ - f₁) + φ (f₂ - f₂) + φ (f₂ - f₃)) +
      q₃ * (φ (f₃ - f₁) + φ (f₃ - f₂) + φ (f₃ - f₃))
    (∀ f₁ f₂ f₃, 1 + q₁ + q₂ + 4 * q₃ ≤ W f₁ f₂ f₃) ∧
    W 1 1 0 = 1 + q₁ + q₂ + 4 * q₃ ∧
    (∀ η, 0 < η → η ≤ 1 →
      (1 : ℝ) < 1 + η ∧ W 1 (1 + η) 0 ≤ 1 + q₁ + q₂ + 4 * q₃ + η) := by
  intro φ W
  have hφ1 : ∀ z, 1 - z ≤ φ z := fun z => le_max_right _ _
  have hφ0 : ∀ z, 0 ≤ φ z := fun z => le_max_left _ _
  -- weighted hinge lower bound: c (1 - z) ≤ d φ z when 0 ≤ c ≤ d
  have hw : ∀ c d z, 0 ≤ c → c ≤ d → c * (1 - z) ≤ d * φ z := by
    intro c d z hc hcd
    rcases le_total 0 (1 - z) with hz | hz
    · calc c * (1 - z) ≤ d * (1 - z) := mul_le_mul_of_nonneg_right hcd hz
        _ ≤ d * φ z := mul_le_mul_of_nonneg_left (hφ1 z) (by linarith)
    · calc c * (1 - z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hz
        _ ≤ d * φ z := mul_nonneg (by linarith) (hφ0 z)
  refine ⟨fun f₁ f₂ f₃ => ?_, ?_, fun η hη hη1 => ⟨by linarith, ?_⟩⟩
  · simp only [W, sub_self]
    have e0 : φ 0 = 1 := by simp [φ]
    rw [e0]
    have a1 := hw (q₂ + q₃ - q₁) q₁ (f₁ - f₃) (by linarith) (by linarith)
    have a2 := hw (q₁ + q₃ - q₂) q₂ (f₂ - f₃) (by linarith) (by linarith)
    have b1 := hφ1 (f₁ - f₂); have b2 := hφ1 (f₂ - f₁)
    have c1 := hφ1 (f₃ - f₁); have c2 := hφ1 (f₃ - f₂)
    nlinarith [mul_le_mul_of_nonneg_left b1 (by linarith : (0:ℝ) ≤ q₁),
      mul_le_mul_of_nonneg_left b2 (by linarith : (0:ℝ) ≤ q₂),
      mul_le_mul_of_nonneg_left c1 h3.le, mul_le_mul_of_nonneg_left c2 h3.le]
  · simp only [W, φ]; norm_num; linarith
  · simp only [W, φ]
    have e1 : max (0:ℝ) (1 - (1 - (1 + η))) = 1 + η := by
      rw [max_eq_right (by linarith)]; ring
    have e2 : max (0:ℝ) (1 - (1 + η - 1)) = 1 - η := by
      rw [max_eq_right (by linarith)]; ring
    have e3 : max (0:ℝ) (1 - (1 + η - 0)) = 0 := max_eq_left (by linarith)
    have e4 : max (0:ℝ) (1 - (0 - (1 + η))) = 2 + η := by
      rw [max_eq_right (by linarith)]; ring
    rw [e1, e2, e3, e4]
    norm_num
    nlinarith
