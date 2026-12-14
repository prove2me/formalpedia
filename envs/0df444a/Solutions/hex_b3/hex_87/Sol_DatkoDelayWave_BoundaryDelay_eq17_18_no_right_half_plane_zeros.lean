-- Prove2me | solution 1 for DatkoDelayWave.BoundaryDelay.eq17_18_no_right_half_plane_zeros
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:37:29.801053+00:00
-- url     : https://prove2.me/submissions/011b6dfd-3df5-4ec2-8438-0b0c99405a79

import Mathlib
import Definitions.hex_09.hex_61.Def_DatkoDelayWave_BoundaryDelay_DelayedWave

open DatkoDelayWave.BoundaryDelay

namespace DatkoZeroFreeAux

/-- `K = e^{-2a}` is positive. -/
private theorem K_pos (a : ℝ) : 0 < K a := Real.exp_pos _

/-- `K = e^{-2a} ≤ 1` when `a ≥ 0`. -/
private theorem K_le_one (a : ℝ) (ha : 0 ≤ a) : K a ≤ 1 := by
  unfold K
  rw [Real.exp_le_one_iff]
  linarith

/-- Factored form of `h`: `h = (ω + a)(1 + K e^{-2ω}) + k ω e^{-εω}(1 - K e^{-2ω})`. -/
private theorem h_factored (a k ε : ℝ) (ω : ℂ) :
    h a k ε ω = (ω + (a : ℂ)) * (1 + (K a : ℂ) * Complex.exp (-2 * ω))
      + (k : ℂ) * ω * Complex.exp (-(ε : ℂ) * ω)
        * (1 - (K a : ℂ) * Complex.exp (-2 * ω)) := by
  unfold h f
  ring

/-- The value at the origin: `h(ε, 0) = a (1 + K)`. -/
private theorem h_zero (a k ε : ℝ) : h a k ε 0 = (a : ℂ) * (1 + (K a : ℂ)) := by
  rw [h_factored]
  simp

/-- `‖ω‖ ≤ ‖ω + a‖` when `a ≥ 0` and `Re ω ≥ 0`. -/
private theorem norm_le_norm_add_ofReal (a : ℝ) (ha : 0 ≤ a) (ω : ℂ) (hω : 0 ≤ ω.re) :
    ‖ω‖ ≤ ‖ω + (a : ℂ)‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply, Complex.normSq_apply]
  have h1 : (ω + (a : ℂ)).re = ω.re + a := by simp
  have h2 : (ω + (a : ℂ)).im = ω.im := by simp
  rw [h1, h2]
  nlinarith [mul_nonneg ha hω, mul_nonneg ha ha]

/-- At a zero `ω ≠ 0` of `h` with `Re ω ≥ 0`, comparing the moduli of the two terms of the
factored form gives `1 - K r ≤ k (1 + K r)`, where `r = e^{-2 Re ω}`. -/
private theorem key (a k ε : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ k) (hε : 0 < ε) (ω : ℂ)
    (hω : 0 ≤ ω.re) (hω0 : ω ≠ 0) (hh : h a k ε ω = 0) :
    1 - K a * Real.exp (-2 * ω.re) ≤ k * (1 + K a * Real.exp (-2 * ω.re)) := by
  have hK0 : 0 < K a := K_pos a
  have hK1 : K a ≤ 1 := K_le_one a ha
  have hr0 : 0 < Real.exp (-2 * ω.re) := Real.exp_pos _
  have hr1 : Real.exp (-2 * ω.re) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  -- moduli of the exponential factors
  have hnE : ‖Complex.exp (-2 * ω)‖ = Real.exp (-2 * ω.re) := by
    rw [Complex.norm_exp]
    simp
  have hnKE : ‖(K a : ℂ) * Complex.exp (-2 * ω)‖ = K a * Real.exp (-2 * ω.re) := by
    rw [norm_mul, hnE, Complex.norm_real, Real.norm_of_nonneg hK0.le]
  have hnD : ‖Complex.exp (-(ε : ℂ) * ω)‖ = Real.exp (-ε * ω.re) := by
    rw [Complex.norm_exp]
    simp
  have hd1 : Real.exp (-ε * ω.re) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hε.le hω]
  -- `h = 0` says that the two terms of the factored form are opposite
  have heq : (ω + (a : ℂ)) * (1 + (K a : ℂ) * Complex.exp (-2 * ω))
      = -((k : ℂ) * ω * Complex.exp (-(ε : ℂ) * ω)
          * (1 - (K a : ℂ) * Complex.exp (-2 * ω))) := by
    rw [h_factored] at hh
    exact eq_neg_of_add_eq_zero_left hh
  -- hence they have the same modulus
  have hnorm : ‖ω + (a : ℂ)‖ * ‖1 + (K a : ℂ) * Complex.exp (-2 * ω)‖
      = k * ‖ω‖ * Real.exp (-ε * ω.re) * ‖1 - (K a : ℂ) * Complex.exp (-2 * ω)‖ := by
    have h0 := congrArg norm heq
    rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_mul, hnD, Complex.norm_real,
      Real.norm_of_nonneg hk] at h0
    exact h0
  -- lower bounds for the two factors on the left
  have hlow1 : ‖ω‖ ≤ ‖ω + (a : ℂ)‖ := norm_le_norm_add_ofReal a ha ω hω
  have hlow2 : 1 - K a * Real.exp (-2 * ω.re)
      ≤ ‖1 + (K a : ℂ) * Complex.exp (-2 * ω)‖ := by
    have h1 : ‖(1 : ℂ)‖ ≤ ‖1 + (K a : ℂ) * Complex.exp (-2 * ω)‖
        + ‖(K a : ℂ) * Complex.exp (-2 * ω)‖ := by
      have h2 := norm_sub_le (1 + (K a : ℂ) * Complex.exp (-2 * ω))
        ((K a : ℂ) * Complex.exp (-2 * ω))
      rwa [add_sub_cancel_right] at h2
    rw [norm_one, hnKE] at h1
    linarith
  -- upper bound for the last factor on the right
  have hup : ‖1 - (K a : ℂ) * Complex.exp (-2 * ω)‖ ≤ 1 + K a * Real.exp (-2 * ω.re) := by
    have h1 := norm_sub_le (1 : ℂ) ((K a : ℂ) * Complex.exp (-2 * ω))
    rwa [norm_one, hnKE] at h1
  have hnn : 0 ≤ 1 - K a * Real.exp (-2 * ω.re) := by
    have h1 : K a * Real.exp (-2 * ω.re) ≤ 1 := mul_le_one₀ hK1 hr0.le hr1
    linarith
  have hnω : 0 < ‖ω‖ := norm_pos_iff.mpr hω0
  -- combine and cancel `‖ω‖ > 0`
  have hchain : ‖ω‖ * (1 - K a * Real.exp (-2 * ω.re))
      ≤ ‖ω‖ * (k * (1 + K a * Real.exp (-2 * ω.re))) := by
    calc ‖ω‖ * (1 - K a * Real.exp (-2 * ω.re))
        ≤ ‖ω + (a : ℂ)‖ * ‖1 + (K a : ℂ) * Complex.exp (-2 * ω)‖ :=
          mul_le_mul hlow1 hlow2 hnn (norm_nonneg _)
      _ = k * ‖ω‖ * Real.exp (-ε * ω.re) * ‖1 - (K a : ℂ) * Complex.exp (-2 * ω)‖ := hnorm
      _ ≤ k * ‖ω‖ * 1 * (1 + K a * Real.exp (-2 * ω.re)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd1 (mul_nonneg hk hnω.le)) hup
            (norm_nonneg _) (by positivity)
      _ = ‖ω‖ * (k * (1 + K a * Real.exp (-2 * ω.re))) := by ring
  exact le_of_mul_le_mul_left hchain hnω

/-- The identity `(1 - c r)(1 + c) - (1 - c)(1 + c r) = 2 c (1 - r)`, in the form of an
implication: the bounds `1 - c r ≤ k (1 + c r)` and `k (1 + c) ≤ 1 - c` force `c (1 - r) ≤ 0`,
hence `1 ≤ r`. -/
private theorem one_le_of_bounds (c r k : ℝ) (hc : 0 < c) (hr : 0 < r)
    (h1 : 1 - c * r ≤ k * (1 + c * r)) (h2 : k * (1 + c) ≤ 1 - c) : 1 ≤ r := by
  have hcr : 0 < c * r := mul_pos hc hr
  have h3 : (1 - c * r) * (1 + c) ≤ (1 - c) * (1 + c * r) := by
    calc (1 - c * r) * (1 + c)
        ≤ k * (1 + c * r) * (1 + c) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = k * (1 + c) * (1 + c * r) := by ring
      _ ≤ (1 - c) * (1 + c * r) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : c * (1 - r) ≤ 0 := by linarith
  by_contra hcon
  have h5 : 0 < c * (1 - r) := mul_pos hc (by linarith)
  linarith

/-- Strict version: `1 - c r ≤ k (1 + c r)` and `k (1 + c) < 1 - c` force `1 < r`. -/
private theorem one_lt_of_bounds (c r k : ℝ) (hc : 0 < c) (hr : 0 < r)
    (h1 : 1 - c * r ≤ k * (1 + c * r)) (h2 : k * (1 + c) < 1 - c) : 1 < r := by
  have hcr : 0 < c * r := mul_pos hc hr
  have h3 : (1 - c * r) * (1 + c) < (1 - c) * (1 + c * r) := by
    calc (1 - c * r) * (1 + c)
        ≤ k * (1 + c * r) * (1 + c) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = k * (1 + c) * (1 + c * r) := by ring
      _ < (1 - c) * (1 + c * r) := mul_lt_mul_of_pos_right h2 (by linarith)
  have h4 : c * (1 - r) < 0 := by linarith
  by_contra hcon
  have h5 : 0 ≤ c * (1 - r) := mul_nonneg hc.le (by linarith)
  linarith

end DatkoZeroFreeAux

theorem solution (a k ε : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hε : 0 < ε) :
    (k ≤ (1 - K a) / (1 + K a) → ∀ ω : ℂ, h a k ε ω = 0 → ω.re ≤ 0) ∧
      (k < (1 - K a) / (1 + K a) → ∀ ω : ℂ, h a k ε ω = 0 → ω.re < 0) := by
  have hK0 : 0 < K a := DatkoZeroFreeAux.K_pos a
  have h1K : 0 < 1 + K a := by linarith
  constructor
  · -- `k ≤ (1 - K)/(1 + K)`: no zero with `Re ω > 0`
    intro hkK ω hh
    by_contra hcon
    have hω : 0 < ω.re := lt_of_not_ge hcon
    have hω0 : ω ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hω
      exact lt_irrefl _ hω
    have hkK' : k * (1 + K a) ≤ 1 - K a := (le_div_iff₀ h1K).mp hkK
    have hkey := DatkoZeroFreeAux.key a k ε ha hk hε ω hω.le hω0 hh
    have hr : 1 ≤ Real.exp (-2 * ω.re) :=
      DatkoZeroFreeAux.one_le_of_bounds (K a) _ k hK0 (Real.exp_pos _) hkey hkK'
    have hr' : Real.exp (-2 * ω.re) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    linarith
  · -- `k < (1 - K)/(1 + K)`: no zero with `Re ω ≥ 0`
    intro hkK ω hh
    by_contra hcon
    have hω : 0 ≤ ω.re := le_of_not_gt hcon
    have hkK' : k * (1 + K a) < 1 - K a := (lt_div_iff₀ h1K).mp hkK
    by_cases hω0 : ω = 0
    · -- `ω = 0`: `h(ε, 0) = a (1 + K) = 0` forces `a = 0`, so `K = 1` and `k < 0`
      rw [hω0, DatkoZeroFreeAux.h_zero] at hh
      have hreal : a * (1 + K a) = 0 := by exact_mod_cast hh
      have ha0 : a = 0 := by
        rcases mul_eq_zero.mp hreal with h6 | h6
        · exact h6
        · linarith
      have hKone : K a = 1 := by
        rw [ha0]
        unfold K
        simp
      rw [hKone] at hkK'
      linarith
    · -- `ω ≠ 0`
      have hkey := DatkoZeroFreeAux.key a k ε ha hk hε ω hω hω0 hh
      have hr : 1 < Real.exp (-2 * ω.re) :=
        DatkoZeroFreeAux.one_lt_of_bounds (K a) _ k hK0 (Real.exp_pos _) hkey hkK'
      have hr' : Real.exp (-2 * ω.re) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      linarith
