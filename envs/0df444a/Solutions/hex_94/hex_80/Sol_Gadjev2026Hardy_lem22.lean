-- Prove2me | solution 1 for Gadjev2026Hardy.lem22
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:39:18.646174+00:00
-- url     : https://prove2.me/submissions/96ba6b52-301a-4141-a6ec-70bd1a1f2325

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

open Finset Real Filter Gadjev2026Hardy

lemma amgm_r {r G S : ℝ} (hr : 0 < r) (hG : 0 ≤ G) (hS : 0 ≤ S) :
    G ^ r * ((1 + r) * S - r * G) ≤ S ^ (r + 1) := by
  rcases le_or_gt ((1 + r) * S - r * G) 0 with h | h
  · have : 0 ≤ S ^ (r+1) := rpow_nonneg hS _
    nlinarith [rpow_nonneg hG r]
  have hS0 : 0 < S := by
    rcases hS.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h; nlinarith
  rcases hG.lt_or_eq with hG0 | hG0
  · set w := G / S with hw
    have hGw : G = S * w := by rw [hw]; field_simp
    have hw0 : 0 < w := by positivity
    rw [hGw, mul_rpow hS0.le hw0.le, rpow_add hS0, rpow_one]
    have key : w ^ r * (1 + r - r * w) ≤ 1 := by
      have h1 : w ^ r ≤ exp (r * (w - 1)) := by
        rw [rpow_def_of_pos hw0, mul_comm]
        exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hw0]) hr.le)
      have hpos : 0 < 1 + r - r * w := by
        have : (1 + r) * S - r * (S * w) = S * (1 + r - r * w) := by ring
        rw [hGw, this] at h; exact pos_of_mul_pos_right h hS0.le
      have h2 : 1 + r - r * w ≤ exp (r - r * w) := by linarith [add_one_le_exp (r - r * w)]
      calc w ^ r * (1 + r - r * w) ≤ exp (r * (w - 1)) * exp (r - r * w) :=
            mul_le_mul h1 h2 hpos.le (exp_pos _).le
        _ = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
    have : S ^ r * w ^ r * ((1 + r) * S - r * (S * w)) = (S ^ r * S) * (w ^ r * (1 + r - r * w)) := by ring
    rw [this]
    have hSr : 0 < S ^ r * S := by positivity
    nlinarith
  · rw [← hG0, zero_rpow hr.ne']; simp; exact rpow_nonneg hS _

lemma pow_bound {p q ε α : ℝ} (hp : 2 < p) (hq : (p - 1) * q = p) (hq1 : 1 < q) (hqp : q < p)
    (hε : 0 < ε) (hε1 : ε < 1) (hα : α ^ 2 < ε / ((p - 2) * (p * q + 1) ^ 2)) :
    (1 + q^2 * α^2) ^ (p - 1) ≤ 1 + (p * q + ε) * α ^ 2 := by
  set y := q^2 * α^2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hp2 : 0 < p - 2 := by linarith
  have hd : 0 < (p - 2) * (p * q + 1) ^ 2 := by positivity
  have hα' : (p - 2) * (p * q + 1) ^ 2 * α^2 < ε := by rwa [lt_div_iff₀ hd, mul_comm] at hα
  have hpy : (p - 1) * y = p * q * α^2 := by rw [hy]; linear_combination (q*α^2) * hq
  rcases le_or_gt p 3 with h3 | h3
  · have hb : (1 + y) ^ (p - 2) ≤ 1 + (p - 2) * y :=
      rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith)
    have : (1 + y) ^ (p - 1) = (1 + y) * (1 + y) ^ (p - 2) := by
      rw [show p - 1 = 1 + (p - 2) by ring, rpow_add (by linarith), rpow_one]
    rw [this]
    calc (1 + y) * (1 + y) ^ (p - 2) ≤ (1 + y) * (1 + (p - 2) * y) :=
          mul_le_mul_of_nonneg_left hb (by linarith)
      _ = 1 + (p - 1) * y + (p - 2) * y^2 := by ring
      _ ≤ _ := by
        rw [hpy]
        have hq2 : q^2 ≤ p * q + 1 := by nlinarith
        have : (p - 2) * y ^ 2 ≤ ε * α^2 := by
          rw [hy]
          have h4 : q^4 ≤ (p*q+1)^2 := by nlinarith
          have : (p - 2) * q^4 * α^2 ≤ ε := by
            have := mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ (p-2) * α^2)
            nlinarith
          nlinarith [sq_nonneg α]
        nlinarith
  · have h1 : (1 + y) ^ (p - 1) ≤ exp ((p - 1) * y) := by
      calc (1 + y) ^ (p - 1) ≤ (exp y) ^ (p - 1) :=
            rpow_le_rpow (by linarith) (by linarith [add_one_le_exp y]) (by linarith)
        _ = exp ((p-1) * y) := by rw [← exp_mul]; ring_nf
    rw [hpy] at h1
    set X := p * q * α^2 with hX
    have hpq1 : p * q < (p*q+1)^2 := by nlinarith
    have hX1 : X ≤ 1 := by
      have : X * 1 ≤ (p - 2) * (p * q + 1) ^ 2 * α^2 := by
        have e1 : (1:ℝ) ≤ p - 2 := by linarith
        have := mul_le_mul_of_nonneg_right e1 (by positivity : (0:ℝ) ≤ (p * q + 1) ^ 2 * α^2)
        rw [hX]; nlinarith [sq_nonneg α, mul_le_mul_of_nonneg_right (le_of_lt hpq1) (sq_nonneg α)]
      linarith
    have hX0 : 0 ≤ X := by positivity
    have h2 : exp X ≤ 1 + X + X^2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := X) (by rw [abs_le]; constructor <;> linarith)
      rw [abs_le] at this; linarith
    have h3' : X^2 ≤ ε * α^2 := by
      have : (p*q)^2 * α^2 ≤ ε := by
        have : (p*q)^2 ≤ (p - 2) * (p * q + 1) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg α)]
      rw [hX]; nlinarith [sq_nonneg α]
    nlinarith

lemma fStar_hasDeriv {p α x : ℝ} (hx : 0 < x) :
    HasDerivAt (fStar p α)
      ((-(1/p)) * x ^ (-(1/p) - 1) * (α * conjExp p * cos (α * log x) + sin (α * log x)) +
        x ^ (-(1/p)) * (α * conjExp p * (-sin (α * log x) * (α * x⁻¹)) + cos (α * log x) * (α * x⁻¹))) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ (-(1/p))) ((-(1/p)) * x ^ (-(1/p) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hθ : HasDerivAt (fun y => α * log y) (α * x⁻¹) x := (Real.hasDerivAt_log hx.ne').const_mul α
  have hG : HasDerivAt (fun y => α * conjExp p * cos (α * log y) + sin (α * log y))
      (α * conjExp p * (-sin (α * log x) * (α * x⁻¹)) + cos (α * log x) * (α * x⁻¹)) x :=
    (hθ.cos.const_mul (α * conjExp p)).add hθ.sin
  exact h1.mul hG

theorem solution {p ε b α x : ℝ} (hp : 2 < p) (hε0 : 0 < ε) (hε1 : ε < 1) (hb : bZero p ε < b)
    (hα : IsAlphaRoot p b α) (hx1 : 1 ≤ x) (hxb : x ≤ b) :
    -(conjExp p * x ^ (1 + 1 / conjExp p) *
        deriv (fun y => fStar p α y ^ (p / conjExp p)) x) / (1 + (p * conjExp p + ε) * α ^ 2) ≤
      Real.sin (α * Real.log x) ^ (p / conjExp p) := by
  obtain ⟨hα1, hα2, htan⟩ := hα
  have hq1 : 1 < conjExp p := by unfold conjExp; rw [one_lt_div (by linarith)]; linarith
  have hqp : conjExp p < p := by unfold conjExp; rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hp1 : p - 1 ≠ 0 := by intro h; linarith
  have hqdef : (p - 1) * conjExp p = p := by unfold conjExp; field_simp
  have hpq : p / conjExp p = p - 1 := by
    rw [div_eq_iff (by linarith)]; linarith
  set q := conjExp p with hq
  have hx0 : 0 < x := by linarith
  -- threshold
  set m := min (q / ((p - q) * (p * q + 1) ^ 2)) (4 / (p * q) ^ 2) with hm
  have hm0 : 0 < m := by
    have : 0 < p - q := by linarith
    have : 0 < q := by linarith
    positivity
  have hb0 : Real.log (bZero p ε) = π / Real.sqrt (m * ε) := by
    unfold bZero; rw [Real.log_exp]
  have hsq : 0 < Real.sqrt (m * ε) := Real.sqrt_pos.2 (by positivity)
  have hbZ : 0 < bZero p ε := by unfold bZero; positivity
  have hlogb : π / Real.sqrt (m * ε) < Real.log b := by
    rw [← hb0]; exact Real.log_lt_log hbZ hb
  have hlogb0 : 0 < Real.log b := lt_trans (by positivity) hlogb
  have hα0 : 0 < α := lt_trans (by positivity) hα1
  have hαsq : α < Real.sqrt (m * ε) := by
    calc α < π / Real.log b := hα2
      _ < π / (π / Real.sqrt (m * ε)) := div_lt_div_of_pos_left pi_pos (by positivity) hlogb
      _ = Real.sqrt (m * ε) := by field_simp
  have hα2' : α ^ 2 < m * ε := by
    have := pow_lt_pow_left₀ hαsq hα0.le (by norm_num : (2:ℕ) ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at this
  have hpmq : p - q = q * (p - 2) := by linear_combination (-1) * hqdef
  have hαε : α ^ 2 < ε / ((p - 2) * (p * q + 1) ^ 2) := by
    have h1 : m ≤ q / ((p - q) * (p * q + 1) ^ 2) := min_le_left _ _
    rw [hpmq] at h1
    have h2 : q / (q * (p - 2) * (p * q + 1) ^ 2) = 1 / ((p - 2) * (p * q + 1) ^ 2) := by
      field_simp
    rw [h2] at h1
    calc α ^ 2 < m * ε := hα2'
      _ ≤ 1 / ((p - 2) * (p * q + 1) ^ 2) * ε := mul_le_mul_of_nonneg_right h1 hε0.le
      _ = _ := by ring
  have hPB := pow_bound hp hqdef hq1 hqp hε0 hε1 hαε
  -- angles
  set θ := α * Real.log x with hθ
  set β := α * Real.log b with hβ
  have hθ0 : 0 ≤ θ := mul_nonneg hα0.le (Real.log_nonneg hx1)
  have hθβ : θ ≤ β := mul_le_mul_of_nonneg_left (Real.log_le_log hx0 hxb) hα0.le
  have hβ1 : π / 2 < β := by
    rw [div_lt_iff₀ (by positivity)] at hα1; rw [hβ]; linarith
  have hβ2 : β < π := by rw [lt_div_iff₀ hlogb0] at hα2; rw [hβ]; linarith
  have hcosβ : cos β < 0 := cos_neg_of_pi_div_two_lt_of_lt hβ1 (by linarith)
  have hsinβ : sin β = -(α * q) * cos β := by
    rw [tan_eq_sin_div_cos] at htan
    have e : sin β = (sin β / cos β) * cos β := by rw [div_mul_cancel₀ _ hcosβ.ne]
    rw [e, show sin β / cos β = -(α * q) by linarith]
  set s := sin θ with hs
  set c := cos θ with hc
  have hs0 : 0 ≤ s := sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  set g := α * q * c + s with hg
  have hg0 : 0 ≤ g := by
    have h1 : 0 ≤ sin (β - θ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [sin_sub, hsinβ] at h1
    have : -cos β * g = -(α * q) * cos β * c - cos β * s := by rw [hg]; ring
    nlinarith
  -- derivative
  have hfx : fStar p α x = x ^ (-(1/p)) * g := rfl
  have hD := (fStar_hasDeriv (p := p) (α := α) hx0).rpow_const (p := p / q) (Or.inr (by rw [hpq]; linarith))
  rw [hD.deriv, hfx]
  set xp := x ^ (-(1/p)) with hxp
  have hxp0 : 0 < xp := by positivity
  set B := (1 + p * q * α^2) * s - (p - 2) * q * α * c with hB
  simp only [← hq, ← hθ, ← hs, ← hc, ← hg]
  have e1 : x ^ (-(1/p) - 1) = xp / x := by rw [rpow_sub_one hx0.ne']
  have e2 : (xp * g) ^ (p / q - 1) = xp ^ (p/q - 1) * g ^ (p/q - 1) := mul_rpow hxp0.le hg0
  have e3 : xp ^ (p/q - 1) = xp ^ (p/q) / xp := by rw [rpow_sub_one hxp0.ne']
  have e4 : x ^ (1 + 1/q) = x * x ^ (1/q) := by rw [rpow_add hx0, rpow_one]
  have hA : 0 < xp ^ (p/q) := by positivity
  have e5 : x ^ (1/q) = 1 / xp ^ (p/q) := by
    rw [eq_div_iff hA.ne', hxp, ← rpow_mul hx0.le, ← rpow_add hx0]
    have : 1/q + -(1/p) * (p/q) = 0 := by field_simp; ring
    rw [this, rpow_zero]
  rw [e1, e2, e3, e4, e5]
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  generalize xp ^ (p/q) = A at hA ⊢
  have hnum : -(q * (x * (1 / A)) *
          ((-(1 / p) * (xp / x) * g + xp * (α * q * (-s * (α * x⁻¹)) + c * (α * x⁻¹))) * (p / q) *
            (A / xp * g ^ (p / q - 1)))) = g ^ (p/q - 1) * (g - p*α*c + p*α^2*q*s) := by
    field_simp
    ring
  have hB' : g - p*α*c + p*α^2*q*s = B := by
    rw [hB, hg]; linear_combination (α * c) * hqdef
  rw [hnum, hB', hpq]
  have hr : 0 < p - 1 - 1 := by linarith
  have hS0 : 0 ≤ (1 + q^2*α^2) * s := by positivity
  have hAM := amgm_r hr hg0 hS0
  have hBeq : (1 + (p - 1 - 1)) * ((1 + q^2*α^2) * s) - (p - 1 - 1) * g = B := by
    rw [hB, hg]; linear_combination (s * α^2 * q) * hqdef
  rw [hBeq, show p - 1 - 1 + 1 = p - 1 by ring, mul_rpow (by positivity) hs0] at hAM
  have hK : 0 < 1 + (p * q + ε) * α ^ 2 := by
    have : 0 < p * q := mul_pos (by linarith) (by linarith)
    positivity
  rw [div_le_iff₀ hK]
  calc g ^ (p - 1 - 1) * B ≤ (1 + q ^ 2 * α ^ 2) ^ (p - 1) * s ^ (p - 1) := hAM
    _ ≤ (1 + (p * q + ε) * α ^ 2) * s ^ (p - 1) :=
        mul_le_mul_of_nonneg_right hPB (rpow_nonneg hs0 _)
    _ = _ := by ring
