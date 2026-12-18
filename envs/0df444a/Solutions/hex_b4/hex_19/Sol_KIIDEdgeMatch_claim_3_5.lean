-- Prove2me | solution 1 for KIIDEdgeMatch.claim_3_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:15:39.829509+00:00
-- url     : https://prove2.me/submissions/0b6907ad-9a8c-4b01-8330-399c5ec344da

import Mathlib

open Classical

theorem solution (c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    ConvexOn ℝ (Set.Ioo 0 c₁) fun x => (c₁ - x) * Real.log ((c₁ - x) / (c₂ + x)) := by
  have tangent (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
      a * (1 + Real.log r) - r*b ≤ a * Real.log (a/b) := by
    have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < r / (a/b))
    rw [Real.log_div hr.ne' (by positivity), div_div_eq_mul_div] at hl
    have hm := mul_le_mul_of_nonneg_left hl ha.le
    rw [mul_sub _ (_ / a), mul_div_cancel₀ _ ha.ne'] at hm
    linarith
  refine ⟨convex_Ioo _ _, ?_⟩
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
  simp only [smul_eq_mul]
  let t := a*x+b*y
  have ht : t ∈ Set.Ioo 0 c₁ := convex_Ioo _ _ ⟨hx,hx'⟩ ⟨hy,hy'⟩ ha hb hab
  obtain ⟨low, high⟩ := ht
  let r := (c₁-t)/(c₂+t)
  have hr : 0 < r := div_pos (sub_pos.mpr high) (by positivity)
  have eq : r * (c₂+t) = c₁-t := div_mul_cancel₀ _ (by positivity)
  have mix (c : ℝ) : (a+b)*c = c := by rw [hab,one_mul]
  have left := mul_le_mul_of_nonneg_left (tangent (c₁-x) (c₂+x) r (by linarith) (by linarith) hr) ha
  have right := mul_le_mul_of_nonneg_left (tangent (c₁-y) (c₂+y) r (by linarith) (by linarith) hr) hb
  change (c₁-t) * Real.log r ≤ _
  unfold t at eq ⊢
  linarith only [left,right,eq,mix c₁,mix (c₁ * Real.log r),mix (r*c₂)]
