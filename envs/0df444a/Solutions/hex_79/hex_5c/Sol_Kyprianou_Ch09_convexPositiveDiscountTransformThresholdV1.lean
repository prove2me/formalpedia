-- Prove2me | solution 1 for Kyprianou.Ch09.convexPositiveDiscountTransformThresholdV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:26:19.374559+00:00
-- url     : https://prove2.me/submissions/a3395e57-0cc0-4957-bbca-149dbe168031

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
set_option autoImplicit false

/-- A positive root of a convex exponent is exactly the threshold of its
strict upper level set, if the exponent starts at zero. -/
theorem solution (ψ : ℝ → ℝ) (q φ : ℝ)
    (hconv : ConvexOn ℝ (Ici 0) ψ) (hzero : ψ 0 = 0)
    (hq : 0 < q) (hφ0 : 0 ≤ φ) (hroot : ψ φ = q) :
    ∀ β : ℝ, 0 ≤ β → (φ < β ↔ q < ψ β) := by
  have hφ : 0 < φ := by
    refine lt_of_le_of_ne hφ0 ?_
    intro h
    rw [← h,hzero] at hroot
    exact hq.ne hroot
  have hsec (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
      ψ a ≤ (a / b) * ψ b := by
    have hr0 : 0 ≤ a / b := div_nonneg ha hb.le
    have hr1 : a / b ≤ 1 := (div_le_one hb).mpr hab
    have hh := hconv.2 (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))
      (Set.mem_Ici.mpr hb.le) (sub_nonneg.mpr hr1) hr0
      (sub_add_cancel (1 : ℝ) (a / b))
    simpa only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ hb.ne',hzero] using hh
  intro β hβ
  constructor
  · intro hβφ
    have hh := hsec φ β hφ0 hβφ.le (hφ.trans hβφ)
    rw [hroot] at hh
    have hf0 : 0 ≤ φ / β := div_nonneg hφ0 (hφ.trans hβφ).le
    have hf1 : φ / β < 1 := (div_lt_one (hφ.trans hβφ)).mpr hβφ
    by_contra! hn
    have hle := hh.trans (mul_le_mul_of_nonneg_left hn hf0)
    nlinarith [mul_pos (sub_pos.mpr hf1) hq]
  · intro hb
    by_contra! hn
    have hle := hsec β φ hβ hn hφ
    rw [hroot] at hle
    exact (not_lt_of_ge (hle.trans (by
      simpa using mul_le_mul_of_nonneg_right ((div_le_one hφ).mpr hn) hq.le))) hb
