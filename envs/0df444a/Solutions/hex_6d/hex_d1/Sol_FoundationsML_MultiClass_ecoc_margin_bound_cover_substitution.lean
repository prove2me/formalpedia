-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_margin_bound_cover_substitution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:21:52.426062+00:00
-- url     : https://prove2.me/submissions/a599c34b-b0fd-4564-b8ef-6864d89b2c3d

import Mathlib

open Real

theorem solution (ℓ d m : ℕ) (hℓ : 2 ≤ ℓ) (hd : 1 ≤ d) (hdm : d ≤ ℓ * m)
    (θ ε : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let N : ℕ := ⌈32 / θ ^ 2 * Real.log (16 * ℓ / ε)⌉₊
    2 * ℓ * Real.exp (-(N * (θ / 4) ^ 2 / 2)) ≤ ε / 8 ∧
      2 * ((Real.exp 1 * ℓ * (2 * m) / d) ^ (d * N) *
          (⌈Real.log ℓ / (2 * (θ / 4) ^ 2)⌉₊ : ℝ)) ≤
        2 * (16 * Real.log ℓ / θ ^ 2 *
          (2 * Real.exp 1 * ℓ * m / d) ^ (32 * d / θ ^ 2 * Real.log (16 * ℓ / ε)) *
          (2 * Real.exp 1 * ℓ * m / d) ^ d) := by
  intro N
  have hℓr : (2:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hdr : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdmr : (d:ℝ) ≤ ℓ * m := by exact_mod_cast hdm
  have hdpos : (0:ℝ) < d := by linarith
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hθ2le : θ ^ 2 ≤ 1 := by nlinarith
  have he1 : (1:ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
  have hlogℓ : 0 < Real.log ℓ := Real.log_pos (by linarith)
  have h16 : 1 ≤ 16 * (ℓ:ℝ) / ε := by
    rw [le_div_iff₀ hε]; nlinarith
  have hL : 0 ≤ Real.log (16 * ℓ / ε) := Real.log_nonneg h16
  set x : ℝ := 32 / θ ^ 2 * Real.log (16 * ℓ / ε) with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hNx : x ≤ N := Nat.le_ceil x
  have hNx1 : (N:ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  constructor
  · -- sloppiness
    have h1 : Real.log (16 * ℓ / ε) ≤ N * (θ / 4) ^ 2 / 2 := by
      have : N * (θ / 4) ^ 2 / 2 = N * θ ^ 2 / 32 := by ring
      rw [this, le_div_iff₀ (by norm_num : (0:ℝ) < 32)]
      have h2 : x * θ ^ 2 = 32 * Real.log (16 * ℓ / ε) := by
        rw [hx]; field_simp
      have h3 : x * θ ^ 2 ≤ N * θ ^ 2 := mul_le_mul_of_nonneg_right hNx hθ2.le
      linarith
    have h2 : Real.exp (-(N * (θ / 4) ^ 2 / 2)) ≤ ε / (16 * ℓ) := by
      calc Real.exp (-(N * (θ / 4) ^ 2 / 2)) ≤ Real.exp (-Real.log (16 * ℓ / ε)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = ε / (16 * ℓ) := by
            rw [Real.exp_neg, Real.exp_log (by positivity : (0:ℝ) < 16 * ℓ / ε), inv_div]
    have hℓ0 : (0:ℝ) < ℓ := by linarith
    calc 2 * ℓ * Real.exp (-(N * (θ / 4) ^ 2 / 2)) ≤ 2 * ℓ * (ε / (16 * ℓ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ε / 8 := by field_simp; ring
  · set B : ℝ := 2 * Real.exp 1 * ℓ * m / d with hB
    have hBeq : Real.exp 1 * ℓ * (2 * m) / d = B := by rw [hB]; ring
    rw [hBeq]
    have hB1 : 1 ≤ B := by
      rw [hB, le_div_iff₀ hdpos]
      have : (1:ℝ) * d ≤ 1 * (ℓ * m) := by linarith
      have h0 : (0:ℝ) ≤ ℓ * m := by positivity
      nlinarith
    have hBpos : 0 < B := by linarith
    -- power bound
    have hpow : B ^ (d * N) ≤ B ^ (32 * d / θ ^ 2 * Real.log (16 * ℓ / ε)) * B ^ d := by
      have e1 : B ^ (d * N) = B ^ ((d:ℝ) * N) := by
        rw [← Real.rpow_natCast]; push_cast; ring_nf
      have e2 : (B ^ d : ℝ) = B ^ (d:ℝ) := (Real.rpow_natCast B d).symm
      rw [e1, e2, ← Real.rpow_add hBpos]
      apply Real.rpow_le_rpow_of_exponent_le hB1
      have : 32 * d / θ ^ 2 * Real.log (16 * ℓ / ε) = d * x := by rw [hx]; ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hNx1.le (le_of_lt hdpos)
      linarith
    -- ceiling bound
    set y : ℝ := Real.log ℓ / (2 * (θ / 4) ^ 2) with hy
    have hyeq : y = 8 * Real.log ℓ / θ ^ 2 := by rw [hy]; field_simp; ring
    have hy1 : 1 ≤ y := by
      rw [hyeq, le_div_iff₀ hθ2]
      have : Real.log 2 ≤ Real.log ℓ := Real.log_le_log (by norm_num) hℓr
      have := Real.log_two_gt_d9
      nlinarith
    have hceil : (⌈y⌉₊ : ℝ) ≤ 2 * (8 * Real.log ℓ / θ ^ 2) := by
      have := Nat.ceil_lt_add_one (le_trans zero_le_one hy1)
      rw [← hyeq]; linarith
    have hc0 : (0:ℝ) ≤ ⌈y⌉₊ := by positivity
    have hP0 : 0 ≤ B ^ (d * N) := by positivity
    calc 2 * (B ^ (d * N) * (⌈y⌉₊ : ℝ))
        ≤ 2 * ((B ^ (32 * d / θ ^ 2 * Real.log (16 * ℓ / ε)) * B ^ d) *
            (2 * (8 * Real.log ℓ / θ ^ 2))) := by
          gcongr
      _ = 2 * (16 * Real.log ℓ / θ ^ 2 *
          B ^ (32 * d / θ ^ 2 * Real.log (16 * ℓ / ε)) * B ^ d) := by ring
