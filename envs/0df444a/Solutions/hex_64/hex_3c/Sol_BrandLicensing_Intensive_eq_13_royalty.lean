-- Prove2me | solution 1 for BrandLicensing.Intensive.eq_13_royalty
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:15:42.587414+00:00
-- url     : https://prove2.me/submissions/7708e7fb-fbe3-413e-aea7-d052bc18ce61

import Mathlib
import Definitions.hex_a1.hex_3c.Def_BrandLicensing_Intensive_Model

open BrandLicensing.Intensive

/-- Owner profit when the margin `(1 − α)c − s` is non-negative: a concave quadratic in `s`. -/
lemma bl13_inner (P : Params) (hr1 : P.ρ < 1) (c s : ℝ) (hs : s ≤ (1 - P.α) * c) :
    piOwnerLic P c s (eE12 P c s) =
      (P.μ * c - P.μ * P.lam * (1 - P.α) * P.ε - c ^ 2 / 2)
        + P.ρ / (2 - P.ρ) * (((1 - P.α) * c + P.μ * P.lam * (1 - P.α)) ^ 2 / 4
          - (s - s13 P c) ^ 2) := by
  have h2 : (0 : ℝ) < 2 - P.ρ := by linarith
  have hX : 0 ≤ (1 - P.α) * c - s := by linarith
  have he : eE12 P c s = P.ρ / (2 - P.ρ) * ((1 - P.α) * c - s) := by
    unfold eE12; rw [max_eq_left hX]
  have hq : 0 ≤ (1 - P.α) * c + eE12 P c s - s := by
    rw [he]
    have hk : (1 - P.α) * c + P.ρ / (2 - P.ρ) * ((1 - P.α) * c - s) - s
        = 2 / (2 - P.ρ) * ((1 - P.α) * c - s) := by field_simp; ring
    rw [hk]; positivity
  unfold piOwnerLic vC
  rw [max_eq_left hq, he, s13]
  field_simp
  ring

/-- Owner profit when the margin is negative: no extension sales, no licensee effort. -/
lemma bl13_outer (P : Params) (c s : ℝ) (hs : (1 - P.α) * c < s) :
    piOwnerLic P c s (eE12 P c s) =
      P.μ * c - P.μ * P.lam * (1 - P.α) * P.ε - c ^ 2 / 2 := by
  have he : eE12 P c s = 0 := by
    unfold eE12; rw [max_eq_right (by linarith)]; ring
  unfold piOwnerLic vC
  rw [he, max_eq_right (by linarith)]
  ring

theorem solution (P : Params) (hP : P.Standing) (hρ : 0 < P.ρ) (hα : P.α < 1)
    (c : ℝ) (hc : 0 < c) (hcl : P.lam * P.μ ≤ c) (s : ℝ) (hs : 0 ≤ s) :
    (∀ s', 0 ≤ s' → piOwnerLic P c s' (eE12 P c s') ≤ piOwnerLic P c s (eE12 P c s)) ↔
      s = s13 P c := by
  obtain ⟨ha0, ha1, ht, hmu, hr0, hr1, hl0, hl1, hε⟩ := hP
  set C := P.μ * c - P.μ * P.lam * (1 - P.α) * P.ε - c ^ 2 / 2 with hC
  set k := P.ρ / (2 - P.ρ) with hk
  set W := ((1 - P.α) * c + P.μ * P.lam * (1 - P.α)) ^ 2 / 4 with hW
  have hkpos : 0 < k := div_pos hρ (by linarith)
  have hb : 0 < 1 - P.α := by linarith
  have hWpos : 0 < W := by
    have : 0 < (1 - P.α) * c + P.μ * P.lam * (1 - P.α) := by
      have : 0 ≤ P.μ * P.lam * (1 - P.α) := by positivity
      have : 0 < (1 - P.α) * c := by positivity
      linarith
    positivity
  have hs13_nn : 0 ≤ s13 P c := by
    unfold s13
    have : 0 ≤ c - P.lam * P.μ := by linarith
    positivity
  have hs13_le : s13 P c ≤ (1 - P.α) * c := by
    unfold s13
    have : 0 ≤ P.lam * P.μ := by positivity
    nlinarith
  have hmax : piOwnerLic P c (s13 P c) (eE12 P c (s13 P c)) = C + k * W := by
    rw [bl13_inner P hr1 c _ hs13_le]; ring
  have hle : ∀ s', piOwnerLic P c s' (eE12 P c s') ≤ C + k * W := by
    intro s'
    rcases le_or_gt s' ((1 - P.α) * c) with h | h
    · rw [bl13_inner P hr1 c s' h]
      have : 0 ≤ k * (s' - s13 P c) ^ 2 := by positivity
      nlinarith
    · rw [bl13_outer P c s' h]
      have : 0 < k * W := mul_pos hkpos hWpos
      linarith
  constructor
  · intro H
    have h1 := H _ hs13_nn
    rw [hmax] at h1
    rcases le_or_gt s ((1 - P.α) * c) with h | h
    · rw [bl13_inner P hr1 c s h] at h1
      have hsq : k * (s - s13 P c) ^ 2 ≤ 0 := by nlinarith
      have : (s - s13 P c) ^ 2 = 0 := by
        have := (mul_nonpos_iff_pos_imp_nonpos.mp hsq).1 hkpos
        nlinarith [sq_nonneg (s - s13 P c)]
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    · rw [bl13_outer P c s h] at h1
      have : 0 < k * W := mul_pos hkpos hWpos
      linarith
  · rintro rfl s' _
    rw [hmax]
    exact hle s'
