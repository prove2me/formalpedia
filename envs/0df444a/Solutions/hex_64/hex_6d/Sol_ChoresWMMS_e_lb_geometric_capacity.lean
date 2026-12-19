-- Prove2me | solution 1 for ChoresWMMS.e_lb_geometric_capacity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:35:51.044251+00:00
-- url     : https://prove2.me/submissions/7685bfa2-2e8d-416b-8fc7-b06996e26b30

import Mathlib

open Finset

/-- `(1+x)^d (1 - d x) ≤ 1` for `0 ≤ x`. -/
theorem aux_pow_mul_le (x : ℝ) (hx : 0 ≤ x) (d : ℕ) : (1 + x) ^ d * (1 - d * x) ≤ 1 := by
  by_cases hdx : d * x ≤ 1
  · have h1 : 1 - d * x ≤ (1 - x) ^ d := by
      by_cases hx1 : x ≤ 1
      · have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) d
        rw [show (1 : ℝ) + -x = 1 - x by ring] at this
        linarith [this]
      · push Not at hx1
        have hd : d = 0 := by
          by_contra hd
          have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
          nlinarith
        subst hd; simp
    calc (1 + x) ^ d * (1 - d * x) ≤ (1 + x) ^ d * (1 - x) ^ d :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) d)
      _ = (1 - x ^ 2) ^ d := by rw [← mul_pow]; ring
      _ ≤ 1 := by
          by_cases hx1 : x ≤ 1
          · exact pow_le_one₀ (by nlinarith) (by nlinarith)
          · push Not at hx1
            have hd : d = 0 := by
              by_contra hd
              have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
              nlinarith
            subst hd; simp
  · push Not at hdx
    have : (1 - d * x) < 0 := by linarith
    have : 0 ≤ (1 + x) ^ d := pow_nonneg (by linarith) d
    nlinarith

theorem solution (t : ℕ) (ht : 4 ≤ t) (ℓ : ℕ) :
    ((1 + 1 / (t : ℝ)) ^ (t - 3)) * ((ℓ : ℝ) + 3) ≤ (t : ℝ) * (1 + 1 / (t : ℝ)) ^ ℓ := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  set g : ℝ := 1 + 1 / (t : ℝ) with hg
  have hg1 : 1 ≤ g := by rw [hg]; have := one_div_pos.mpr htpos; linarith
  have hx : (0 : ℝ) ≤ 1 / (t : ℝ) := (one_div_pos.mpr htpos).le
  by_cases hl : t - 3 ≤ ℓ
  · -- ℓ = (t-3) + d, Bernoulli: g^d ≥ 1 + d/t
    obtain ⟨d, hd⟩ : ∃ d, ℓ = (t - 3) + d := ⟨ℓ - (t - 3), by omega⟩
    have hb : 1 + (d : ℝ) * (1 / (t : ℝ)) ≤ g ^ d := one_add_mul_le_pow (by linarith) d
    have hl3 : (ℓ : ℝ) + 3 = t + d := by
      rw [hd]; push_cast [show 3 ≤ t by omega]; ring
    rw [hl3, hd, pow_add]
    have hq : 0 ≤ g ^ (t - 3) := pow_nonneg (by linarith) _
    have : (t : ℝ) + d ≤ t * g ^ d := by
      have := mul_le_mul_of_nonneg_left hb htpos.le
      rw [mul_add, mul_one] at this
      have e : (t : ℝ) * (d * (1 / t)) = d := by field_simp
      linarith
    nlinarith
  · push Not at hl
    -- t - 3 = ℓ + d with d ≥ 1: g^d (ℓ+3) ≤ t, i.e. g^d (1 - d/t) ≤ 1
    obtain ⟨d, hd⟩ : ∃ d, t - 3 = ℓ + d := ⟨t - 3 - ℓ, by omega⟩
    have hl3 : (ℓ : ℝ) + 3 = t - d := by
      have : (ℓ : ℝ) + d = t - 3 := by
        have h' : ℓ + d = t - 3 := hd.symm
        have : ((ℓ + d : ℕ) : ℝ) = ((t - 3 : ℕ) : ℝ) := by rw [h']
        push_cast [show 3 ≤ t by omega] at this; linarith
      linarith
    rw [hl3, hd, pow_add]
    have key := aux_pow_mul_le (1 / (t : ℝ)) hx d
    have e : (1 : ℝ) - d * (1 / t) = (t - d) / t := by field_simp
    rw [e] at key
    have key' : g ^ d * (t - d) ≤ t := by
      have := mul_le_mul_of_nonneg_right key htpos.le
      rw [mul_assoc, div_mul_cancel₀ _ htpos.ne', one_mul] at this
      exact this
    have hgl : 0 ≤ g ^ ℓ := pow_nonneg (by linarith) _
    calc g ^ ℓ * g ^ d * ((t : ℝ) - d) = g ^ ℓ * (g ^ d * (t - d)) := by ring
      _ ≤ g ^ ℓ * t := mul_le_mul_of_nonneg_left key' hgl
      _ = t * g ^ ℓ := by ring
