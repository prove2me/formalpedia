-- Prove2me | solution 1 for CEPolytopeHard.eq_18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:41:35.318448+00:00
-- url     : https://prove2.me/submissions/ac69556c-4070-4dc3-87fb-95c7c95fd8a7

import Mathlib
set_option autoImplicit false
theorem solution (q : ℕ) (hq : 1 ≤ q) (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) (M ρ₀ ε ρ : ℝ)
    (hM : M = (⌈64 * (3 * (q : ℝ) + 1) ^ 2 / ζ ^ 2⌉₊ : ℝ))
    (hρ₀ : ρ₀ = ζ / (32 * ((q : ℝ) + 1) * M))
    (hε : ε = (2 : ℝ) ^ (-⌈Real.logb 2 (4 / ρ₀ ^ 2)⌉))
    (m : ℕ) (hm0 : 0 < m) (hm : (4 : ℝ) ^ (-((m : ℤ) + 1)) ≤ ρ₀ ^ 2 / 4)
    (hρ : ρ = Real.sqrt (ε + (4 : ℝ) ^ (-((m : ℤ) + 1)))) :
    ρ ≤ ρ₀ ∧
    2 * (1 + q * M) * ρ ≤ ζ / 16 * ((1 + q * M) / ((q + 1) * M)) ∧
    ζ / 16 * ((1 + q * M) / ((q + 1) * M)) ≤ ζ / 16 ∧
    (2 * q + 1) * ρ ≤ (2 * q + 1) * ζ / (32 * (q + 1) * M) ∧
    (2 * q + 1) * ζ / (32 * (q + 1) * M) ≤ 1 / M ∧
    3 * q * Real.sqrt (M⁻¹ + (2 * q + 1) * ρ) ≤ 3 * q * Real.sqrt (2 / M) ∧
    3 * q * Real.sqrt (2 / M) ≤ Real.sqrt 2 * ζ / 8 * (3 * q / (3 * q + 1)) ∧
    Real.sqrt 2 * ζ / 8 * (3 * q / (3 * q + 1)) ≤ Real.sqrt 2 * ζ / 8 ∧
    2 * (1 + q * M) * ρ + 3 * q * Real.sqrt (M⁻¹ + (2 * q + 1) * ρ) < ζ := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hMge : 64 * (3 * (q : ℝ) + 1) ^ 2 / ζ ^ 2 ≤ M := by rw [hM]; exact Nat.le_ceil _
  have hζ2 : ζ ^ 2 ≤ 1 := by nlinarith
  have hbig : 64 * (3 * (q : ℝ) + 1) ^ 2 ≤ 64 * (3 * (q : ℝ) + 1) ^ 2 / ζ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (3 * (q:ℝ) + 1)]
  have hM1 : (1 : ℝ) ≤ M := by nlinarith
  have hMpos : 0 < M := by linarith
  have hρ₀pos : 0 < ρ₀ := by rw [hρ₀]; positivity
  have hε' : ε ≤ ρ₀ ^ 2 / 4 := by
    rw [hε]
    have hx : 0 < 4 / ρ₀ ^ 2 := by positivity
    have h1 : (2 : ℝ) ^ (-⌈Real.logb 2 (4 / ρ₀ ^ 2)⌉) = (2 : ℝ) ^ (((-⌈Real.logb 2 (4 / ρ₀ ^ 2)⌉ : ℤ) : ℝ)) :=
      (Real.rpow_intCast 2 _).symm
    rw [h1]
    have h2 : (2 : ℝ) ^ (((-⌈Real.logb 2 (4 / ρ₀ ^ 2)⌉ : ℤ) : ℝ)) ≤ (2 : ℝ) ^ (-Real.logb 2 (4 / ρ₀ ^ 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith [Int.le_ceil (Real.logb 2 (4 / ρ₀ ^ 2))]
    have h3 : (2 : ℝ) ^ (-Real.logb 2 (4 / ρ₀ ^ 2)) = ρ₀ ^ 2 / 4 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx]
      field_simp
    linarith
  have hρle : ρ ≤ ρ₀ := by
    rw [hρ]
    apply Real.sqrt_le_iff.mpr
    refine ⟨hρ₀pos.le, ?_⟩
    nlinarith [sq_nonneg ρ₀]
  have hρnn : 0 ≤ ρ := by rw [hρ]; exact Real.sqrt_nonneg _
  have hid1 : ζ / 16 * ((1 + q * M) / ((q + 1) * M)) = 2 * (1 + q * M) * ρ₀ := by
    rw [hρ₀]; field_simp; ring
  have hid2 : (2 * q + 1) * ζ / (32 * (q + 1) * M) = (2 * q + 1) * ρ₀ := by
    rw [hρ₀]; field_simp
  have c1 : 2 * (1 + q * M) * ρ ≤ ζ / 16 * ((1 + q * M) / ((q + 1) * M)) := by
    rw [hid1]; apply mul_le_mul_of_nonneg_left hρle; positivity
  have c2 : ζ / 16 * ((1 + q * M) / ((q + 1) * M)) ≤ ζ / 16 := by
    have : (1 + q * M) / ((q + 1) * M) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc ζ / 16 * ((1 + q * M) / ((q + 1) * M)) ≤ ζ / 16 * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = ζ / 16 := by ring
  have c3 : (2 * q + 1) * ρ ≤ (2 * q + 1) * ζ / (32 * (q + 1) * M) := by
    rw [hid2]; apply mul_le_mul_of_nonneg_left hρle; positivity
  have c4 : (2 * q + 1) * ζ / (32 * (q + 1) * M) ≤ 1 / M := by
    rw [div_le_div_iff₀ (by positivity) hMpos]
    have : (2 * (q:ℝ) + 1) * ζ ≤ 32 * (q + 1) := by nlinarith
    nlinarith
  have c5 : 3 * q * Real.sqrt (M⁻¹ + (2 * q + 1) * ρ) ≤ 3 * q * Real.sqrt (2 / M) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    have : M⁻¹ = 1 / M := by ring
    rw [this]; have : (2:ℝ) / M = 1 / M + 1 / M := by ring
    rw [this]; linarith
  have c6 : 3 * q * Real.sqrt (2 / M) ≤ Real.sqrt 2 * ζ / 8 * (3 * q / (3 * q + 1)) := by
    have hs : Real.sqrt (2 / M) = Real.sqrt 2 / Real.sqrt M := by
      rw [Real.sqrt_div (by norm_num)]
    rw [hs]
    have hsM : 8 * (3 * (q:ℝ) + 1) / ζ ≤ Real.sqrt M := by
      apply Real.le_sqrt_of_sq_le
      rw [div_pow]
      have : (8 * (3 * (q:ℝ) + 1)) ^ 2 / ζ ^ 2 = 64 * (3 * (q : ℝ) + 1) ^ 2 / ζ ^ 2 := by ring
      linarith
    have hsMpos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
    have h2 : 0 < Real.sqrt 2 := by positivity
    rw [div_le_iff₀ (by positivity) ] at hsM
    rw [mul_div_assoc', div_le_iff₀ hsMpos]
    have : Real.sqrt 2 * ζ / 8 * (3 * q / (3 * q + 1)) * Real.sqrt M
        = Real.sqrt 2 * (3 * q) * (ζ * Real.sqrt M) / (8 * (3 * q + 1)) := by
      field_simp
    rw [this, le_div_iff₀ (by positivity)]
    have h3 : 0 ≤ Real.sqrt 2 * (3 * q) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsM h3]
  have c7 : Real.sqrt 2 * ζ / 8 * (3 * q / (3 * q + 1)) ≤ Real.sqrt 2 * ζ / 8 := by
    have : 3 * (q:ℝ) / (3 * q + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc Real.sqrt 2 * ζ / 8 * (3 * q / (3 * q + 1)) ≤ Real.sqrt 2 * ζ / 8 * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  refine ⟨hρle, c1, c2, c3, c4, c5, c6, c7, ?_⟩
  have hs2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith
