-- Prove2me | solution 1 for RGGThreshold.rbf52_num
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:02:11.664081+00:00
-- url     : https://prove2.me/submissions/54ea4d27-638f-4784-b0ca-f12c197561f6

import Mathlib

namespace RBF52num

lemma f_iD (s iD : ℝ) (hs : 1 ≤ s) (hiD0 : 0 < iD) (hsiD : s ^ 2 * iD ≤ 1) :
    iD ≤ 1 ∧ s ^ 2 * iD ^ 2 ≤ 1 ∧ s ^ 3 * iD ^ 2 ≤ 1 := by
  have hs0 : 0 < s := by linarith
  have h1 : 1 ≤ s ^ 2 := by nlinarith
  have hi : iD ≤ 1 := by nlinarith
  refine ⟨hi, by nlinarith, ?_⟩
  have h3 : s ^ 3 * iD ^ 2 ≤ s ^ 4 * iD ^ 2 := by
    have : s ^ 3 ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h4 : s ^ 4 * iD ^ 2 = (s ^ 2 * iD) ^ 2 := by ring
  have h5 : (s ^ 2 * iD) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ s ^ 2 * iD := by positivity
    nlinarith
  linarith

lemma S1 (s q iD ℓ C₄ : ℝ) (hsq : 1 ≤ s * q) (hiD0 : 0 < iD) (hℓ : 1 ≤ ℓ) (hC₄ : 0 ≤ C₄) :
    s ^ 2 * (2 * C₄ * 4097 * ℓ ^ 4 * iD ^ 2) ≤ 8194 * C₄ * ℓ ^ 4 * (s ^ 3 * q * iD ^ 2) := by
  have h0 : 0 ≤ s ^ 2 * iD ^ 2 := by positivity
  have h1 : s ^ 2 * iD ^ 2 ≤ s ^ 3 * q * iD ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq h0
    linarith [show s ^ 2 * iD ^ 2 * (s * q) = s ^ 3 * q * iD ^ 2 by ring]
  have h2 : 0 ≤ 8194 * C₄ * ℓ ^ 4 := by positivity
  calc s ^ 2 * (2 * C₄ * 4097 * ℓ ^ 4 * iD ^ 2) = 8194 * C₄ * ℓ ^ 4 * (s ^ 2 * iD ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2

lemma S2 (s q iD ℓ K u z Lsum : ℝ) (hs : 1 ≤ s) (hq0 : 0 < q) (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K)
    (hu0 : 0 ≤ u) (hu : u ≤ s ^ 2 * iD ^ 2) (hz0 : 0 ≤ z) (hz : z ≤ 3 * ℓ)
    (hLs : |Lsum| ≤ 6 * ℓ * K * s * q * ℓ) :
    u / 2 * z * |Lsum| ≤ 9 * K * ℓ ^ 4 * (s ^ 3 * q * iD ^ 2) := by
  have h1 : u / 2 * z ≤ s ^ 2 * iD ^ 2 / 2 * (3 * ℓ) :=
    mul_le_mul (by linarith) hz hz0 (by positivity)
  have h2 := mul_le_mul h1 hLs (abs_nonneg _) (by positivity)
  have h3 : s ^ 2 * iD ^ 2 / 2 * (3 * ℓ) * (6 * ℓ * K * s * q * ℓ) =
      9 * K * ℓ ^ 3 * (s ^ 3 * q * iD ^ 2) := by ring
  have h4 : 9 * K * ℓ ^ 3 * (s ^ 3 * q * iD ^ 2) ≤ 9 * K * ℓ ^ 4 * (s ^ 3 * q * iD ^ 2) := by
    have : ℓ ^ 3 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
    have h5 : 0 ≤ 9 * K * (s ^ 3 * q * iD ^ 2) := by positivity
    nlinarith
  linarith

lemma T1 (s q iD ℓ K : ℝ) (hs : 1 ≤ s) (hq0 : 0 < q) (hq1 : q ≤ 1) (hiD0 : 0 < iD)
    (hsiD : s ^ 2 * iD ≤ 1) (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) :
    4 * (s ^ 2 * iD ^ 2) ^ 2 * (4 * ℓ) * (6 * ℓ * K * q ^ 2 * s ^ 2) ≤
      96 * K * ℓ ^ 4 * (s ^ 3 * q * iD ^ 2) := by
  obtain ⟨-, -, h3⟩ := f_iD s iD hs hiD0 hsiD
  have hX : 0 ≤ s ^ 3 * q * iD ^ 2 := by positivity
  have k1 : q * s ^ 3 * iD ^ 2 ≤ 1 := by
    have : q * (s ^ 3 * iD ^ 2) ≤ 1 * 1 := mul_le_mul hq1 h3 (by positivity) zero_le_one
    linarith [show q * (s ^ 3 * iD ^ 2) = q * s ^ 3 * iD ^ 2 by ring]
  have k2 : q ^ 2 * s ^ 6 * iD ^ 4 ≤ s ^ 3 * q * iD ^ 2 := by
    have := mul_le_mul_of_nonneg_left k1 hX
    linarith [show s ^ 3 * q * iD ^ 2 * (q * s ^ 3 * iD ^ 2) = q ^ 2 * s ^ 6 * iD ^ 4 by ring]
  have k3 : K * ℓ ^ 2 ≤ K * ℓ ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hℓ (by norm_num)) hK
  have hKl : 0 ≤ K * ℓ ^ 2 := by positivity
  calc _ = 96 * (K * ℓ ^ 2) * (q ^ 2 * s ^ 6 * iD ^ 4) := by ring
    _ ≤ 96 * (K * ℓ ^ 2) * (s ^ 3 * q * iD ^ 2) := by
        apply mul_le_mul_of_nonneg_left k2; positivity
    _ ≤ 96 * (K * ℓ ^ 4) * (s ^ 3 * q * iD ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hX; linarith
    _ = _ := by ring

lemma T2 (s iD ℓ : ℝ) (hs : 1 ≤ s) (hiD0 : 0 < iD) (hsiD : s ^ 2 * iD ≤ 1) (hℓ : 1 ≤ ℓ) :
    4 * (s ^ 2 * iD ^ 2) ^ 2 * (4 * ℓ) * (10 * ℓ * s ^ 3 * iD) ≤ 160 * ℓ ^ 4 * (s ^ 5 * iD ^ 3) := by
  obtain ⟨-, h2, -⟩ := f_iD s iD hs hiD0 hsiD
  have hY : 0 ≤ s ^ 5 * iD ^ 3 := by positivity
  have k1 : s ^ 7 * iD ^ 5 ≤ s ^ 5 * iD ^ 3 := by
    have := mul_le_mul_of_nonneg_left h2 hY
    linarith [show s ^ 5 * iD ^ 3 * (s ^ 2 * iD ^ 2) = s ^ 7 * iD ^ 5 by ring]
  have k3 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
  calc _ = 160 * ℓ ^ 2 * (s ^ 7 * iD ^ 5) := by ring
    _ ≤ 160 * ℓ ^ 2 * (s ^ 5 * iD ^ 3) := by
        apply mul_le_mul_of_nonneg_left k1; positivity
    _ ≤ 160 * ℓ ^ 4 * (s ^ 5 * iD ^ 3) := by
        apply mul_le_mul_of_nonneg_right _ hY; linarith

lemma T3 (s q iD ℓ K : ℝ) (hs : 1 ≤ s) (hq0 : 0 < q) (hq1 : q ≤ 1) (hiD0 : 0 < iD) (hℓ : 1 ≤ ℓ)
    (hK : 0 ≤ K) :
    12 * (10 * ℓ * s * iD ^ 2) * (4 * ℓ) * (6 * ℓ * K * q ^ 2 * s ^ 2) ≤
      2880 * K * ℓ ^ 4 * (s ^ 3 * q * iD ^ 2) := by
  have k1 : q ^ 2 ≤ q := by nlinarith
  have hA : 0 ≤ K * ℓ ^ 3 * s ^ 3 * iD ^ 2 := by positivity
  have k3 : ℓ ^ 3 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
  have hB : 0 ≤ K * s ^ 3 * iD ^ 2 * q := by positivity
  calc _ = 2880 * (K * ℓ ^ 3 * s ^ 3 * iD ^ 2) * q ^ 2 := by ring
    _ ≤ 2880 * (K * ℓ ^ 3 * s ^ 3 * iD ^ 2) * q := by
        apply mul_le_mul_of_nonneg_left k1; positivity
    _ = 2880 * (K * s ^ 3 * iD ^ 2 * q) * ℓ ^ 3 := by ring
    _ ≤ 2880 * (K * s ^ 3 * iD ^ 2 * q) * ℓ ^ 4 := by
        apply mul_le_mul_of_nonneg_left k3; positivity
    _ = _ := by ring

lemma T4 (s iD ℓ : ℝ) (hs : 1 ≤ s) (hiD0 : 0 < iD) (hℓ : 1 ≤ ℓ) :
    12 * (10 * ℓ * s * iD ^ 2) * (4 * ℓ) * (10 * ℓ * s ^ 3 * iD) ≤ 4800 * ℓ ^ 4 * (s ^ 5 * iD ^ 3) := by
  have k1 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs (by norm_num)
  have k3 : ℓ ^ 3 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
  calc _ = 4800 * (ℓ ^ 3 * iD ^ 3) * s ^ 4 := by ring
    _ ≤ 4800 * (ℓ ^ 3 * iD ^ 3) * s ^ 5 := by
        apply mul_le_mul_of_nonneg_left k1; positivity
    _ = 4800 * (s ^ 5 * iD ^ 3) * ℓ ^ 3 := by ring
    _ ≤ 4800 * (s ^ 5 * iD ^ 3) * ℓ ^ 4 := by
        apply mul_le_mul_of_nonneg_left k3; positivity
    _ = _ := by ring

lemma S3 (s q iD ℓ K u ε γ Labs : ℝ) (hs : 1 ≤ s) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hiD0 : 0 < iD) (hsiD : s ^ 2 * iD ≤ 1) (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K)
    (hu0 : 0 ≤ u) (hu : u ≤ s ^ 2 * iD ^ 2) (hε0 : 0 ≤ ε) (hε : ε ≤ 10 * ℓ * s * iD ^ 2)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 10 * ℓ * s * iD) (hL0 : 0 ≤ Labs)
    (hL : Labs ≤ 6 * ℓ * K * q ^ 2 * s ^ 2) :
    (4 * u ^ 2 + 12 * ε) * (4 * ℓ) * (Labs + s ^ 2 * γ) ≤
      (96 * K + 160 + 2880 * K + 4800) * ℓ ^ 4 * (s ^ 3 * q * iD ^ 2 + s ^ 5 * iD ^ 3) := by
  have hu2 : u ^ 2 ≤ (s ^ 2 * iD ^ 2) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have hγn : s ^ 2 * γ ≤ 10 * ℓ * s ^ 3 * iD := by
    have := mul_le_mul_of_nonneg_left hγ (sq_nonneg s)
    linarith [show s ^ 2 * (10 * ℓ * s * iD) = 10 * ℓ * s ^ 3 * iD by ring]
  have hA : 4 * u ^ 2 + 12 * ε ≤ 4 * (s ^ 2 * iD ^ 2) ^ 2 + 12 * (10 * ℓ * s * iD ^ 2) := by
    linarith
  have hB : Labs + s ^ 2 * γ ≤ 6 * ℓ * K * q ^ 2 * s ^ 2 + 10 * ℓ * s ^ 3 * iD := by linarith
  have hA0 : 0 ≤ 4 * u ^ 2 + 12 * ε := by positivity
  have hB0 : 0 ≤ Labs + s ^ 2 * γ := by positivity
  have h1 : (4 * u ^ 2 + 12 * ε) * (4 * ℓ) * (Labs + s ^ 2 * γ) ≤
      (4 * (s ^ 2 * iD ^ 2) ^ 2 + 12 * (10 * ℓ * s * iD ^ 2)) * (4 * ℓ) *
        (6 * ℓ * K * q ^ 2 * s ^ 2 + 10 * ℓ * s ^ 3 * iD) := by
    apply mul_le_mul _ hB hB0 (by positivity)
    exact mul_le_mul_of_nonneg_right hA (by positivity)
  have t1 := T1 s q iD ℓ K hs hq0 hq1 hiD0 hsiD hℓ hK
  have t2 := T2 s iD ℓ hs hiD0 hsiD hℓ
  have t3 := T3 s q iD ℓ K hs hq0 hq1 hiD0 hℓ hK
  have t4 := T4 s iD ℓ hs hiD0 hℓ
  have eq : (4 * (s ^ 2 * iD ^ 2) ^ 2 + 12 * (10 * ℓ * s * iD ^ 2)) * (4 * ℓ) *
      (6 * ℓ * K * q ^ 2 * s ^ 2 + 10 * ℓ * s ^ 3 * iD) =
      4 * (s ^ 2 * iD ^ 2) ^ 2 * (4 * ℓ) * (6 * ℓ * K * q ^ 2 * s ^ 2) +
      4 * (s ^ 2 * iD ^ 2) ^ 2 * (4 * ℓ) * (10 * ℓ * s ^ 3 * iD) +
      12 * (10 * ℓ * s * iD ^ 2) * (4 * ℓ) * (6 * ℓ * K * q ^ 2 * s ^ 2) +
      12 * (10 * ℓ * s * iD ^ 2) * (4 * ℓ) * (10 * ℓ * s ^ 3 * iD) := by ring
  have n1 : 0 ≤ K * ℓ ^ 4 * (s ^ 5 * iD ^ 3) := by positivity
  have n2 : 0 ≤ ℓ ^ 4 * (s ^ 3 * q * iD ^ 2) := by positivity
  rw [eq] at h1
  linarith

lemma S3' (s q iD ℓ K u γ Labs : ℝ) (hs : 1 ≤ s) (hq0 : 0 < q) (hq1 : q ≤ 1) (hiD0 : 0 < iD)
    (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) (hu0 : 0 ≤ u) (hu : u ≤ s ^ 2 * iD ^ 2)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 10 * ℓ * s * iD) (hL0 : 0 ≤ Labs)
    (hL : Labs ≤ 6 * ℓ * K * q ^ 2 * s ^ 2) :
    u / 2 * (4 * ℓ * γ * s ^ 2 + γ * Labs) ≤ (20 + 30 * K) * ℓ ^ 4 * (s ^ 5 * iD ^ 3) := by
  have hA : u / 2 ≤ s ^ 2 * iD ^ 2 / 2 := by linarith
  have hB1 : 4 * ℓ * γ * s ^ 2 ≤ 4 * ℓ * (10 * ℓ * s * iD) * s ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
    exact mul_le_mul_of_nonneg_left hγ (by positivity)
  have hB2 : γ * Labs ≤ (10 * ℓ * s * iD) * (6 * ℓ * K * q ^ 2 * s ^ 2) :=
    mul_le_mul hγ hL hL0 (by positivity)
  have h1 : u / 2 * (4 * ℓ * γ * s ^ 2 + γ * Labs) ≤
      s ^ 2 * iD ^ 2 / 2 * (4 * ℓ * (10 * ℓ * s * iD) * s ^ 2 +
        10 * ℓ * s * iD * (6 * ℓ * K * q ^ 2 * s ^ 2)) :=
    mul_le_mul hA (by linarith) (by positivity) (by positivity)
  have eq : s ^ 2 * iD ^ 2 / 2 * (4 * ℓ * (10 * ℓ * s * iD) * s ^ 2 +
      10 * ℓ * s * iD * (6 * ℓ * K * q ^ 2 * s ^ 2)) =
      20 * ℓ ^ 2 * (s ^ 5 * iD ^ 3) + 30 * (K * ℓ ^ 2 * q ^ 2) * (s ^ 5 * iD ^ 3) := by ring
  rw [eq] at h1
  have hY : 0 ≤ s ^ 5 * iD ^ 3 := by positivity
  have k2 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
  have k1 : q ^ 2 ≤ 1 := by nlinarith
  have a1 : 20 * ℓ ^ 2 * (s ^ 5 * iD ^ 3) ≤ 20 * ℓ ^ 4 * (s ^ 5 * iD ^ 3) := by
    apply mul_le_mul_of_nonneg_right _ hY; linarith
  have a2 : K * ℓ ^ 2 * q ^ 2 ≤ K * ℓ ^ 4 := by
    have h0 : 0 ≤ K * ℓ ^ 2 := by positivity
    calc K * ℓ ^ 2 * q ^ 2 ≤ K * ℓ ^ 2 * 1 := mul_le_mul_of_nonneg_left k1 h0
      _ ≤ K * ℓ ^ 4 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left k2 hK
  have a3 : 30 * (K * ℓ ^ 2 * q ^ 2) * (s ^ 5 * iD ^ 3) ≤ 30 * (K * ℓ ^ 4) * (s ^ 5 * iD ^ 3) := by
    apply mul_le_mul_of_nonneg_right _ hY; linarith
  have e : (20 + 30 * K) * ℓ ^ 4 * (s ^ 5 * iD ^ 3) =
      20 * ℓ ^ 4 * (s ^ 5 * iD ^ 3) + 30 * (K * ℓ ^ 4) * (s ^ 5 * iD ^ 3) := by ring
  linarith

lemma S4 (s q iD ℓ K Cc γ Δ Labs : ℝ) (hs : 1 ≤ s) (hq0 : 0 < q) (hq1 : q ≤ 1) (hiD0 : 0 < iD)
    (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) (hCc : 0 ≤ Cc) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 10 * ℓ * s * iD)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 8 * Cc * ℓ ^ 3 * iD ^ 2) (hL0 : 0 ≤ Labs)
    (hL : Labs ≤ 6 * ℓ * K * q ^ 2 * s ^ 2) :
    2 * Δ * (Labs + s ^ 2 * γ) ≤
      (96 * Cc * K + 160 * Cc) * ℓ ^ 4 * (s ^ 3 * q * iD ^ 2 + s ^ 5 * iD ^ 3) := by
  have hγn : s ^ 2 * γ ≤ 10 * ℓ * s ^ 3 * iD := by
    have := mul_le_mul_of_nonneg_left hγ (sq_nonneg s)
    linarith [show s ^ 2 * (10 * ℓ * s * iD) = 10 * ℓ * s ^ 3 * iD by ring]
  have hB : Labs + s ^ 2 * γ ≤ 6 * ℓ * K * q ^ 2 * s ^ 2 + 10 * ℓ * s ^ 3 * iD := by linarith
  have h1 : 2 * Δ * (Labs + s ^ 2 * γ) ≤
      2 * (8 * Cc * ℓ ^ 3 * iD ^ 2) * (6 * ℓ * K * q ^ 2 * s ^ 2 + 10 * ℓ * s ^ 3 * iD) :=
    mul_le_mul (by linarith) hB (by positivity) (by positivity)
  have eq : 2 * (8 * Cc * ℓ ^ 3 * iD ^ 2) * (6 * ℓ * K * q ^ 2 * s ^ 2 + 10 * ℓ * s ^ 3 * iD) =
      96 * (Cc * K * ℓ ^ 4) * (q ^ 2 * s ^ 2 * iD ^ 2) + 160 * (Cc * ℓ ^ 4) * (s ^ 3 * iD ^ 3) := by
    ring
  rw [eq] at h1
  have k1 : q ^ 2 * s ^ 2 ≤ s ^ 3 * q := by
    have h0 : q * s ^ 2 ≤ s ^ 3 := by
      have : q * s ^ 2 ≤ 1 * s ^ 2 := mul_le_mul_of_nonneg_right hq1 (sq_nonneg s)
      have : s ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ hs (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_left h0 hq0.le
    linarith [show q * (q * s ^ 2) = q ^ 2 * s ^ 2 by ring, show q * s ^ 3 = s ^ 3 * q by ring]
  have k2 : s ^ 3 ≤ s ^ 5 := pow_le_pow_right₀ hs (by norm_num)
  have a1 : q ^ 2 * s ^ 2 * iD ^ 2 ≤ s ^ 3 * q * iD ^ 2 :=
    mul_le_mul_of_nonneg_right k1 (by positivity)
  have a2 : s ^ 3 * iD ^ 3 ≤ s ^ 5 * iD ^ 3 := mul_le_mul_of_nonneg_right k2 (by positivity)
  have c1 : 0 ≤ Cc * K * ℓ ^ 4 := by positivity
  have c2 : 0 ≤ Cc * ℓ ^ 4 := by positivity
  have b1 := mul_le_mul_of_nonneg_left a1 c1
  have b2 := mul_le_mul_of_nonneg_left a2 c2
  have n1 : 0 ≤ Cc * K * ℓ ^ 4 * (s ^ 5 * iD ^ 3) := by positivity
  have n2 : 0 ≤ Cc * ℓ ^ 4 * (s ^ 3 * q * iD ^ 2) := by positivity
  have e : (96 * Cc * K + 160 * Cc) * ℓ ^ 4 * (s ^ 3 * q * iD ^ 2 + s ^ 5 * iD ^ 3) =
      96 * (Cc * K * ℓ ^ 4 * (s ^ 3 * q * iD ^ 2)) + 160 * (Cc * ℓ ^ 4 * (s ^ 5 * iD ^ 3)) +
      96 * (Cc * K * ℓ ^ 4 * (s ^ 5 * iD ^ 3)) + 160 * (Cc * ℓ ^ 4 * (s ^ 3 * q * iD ^ 2)) := by ring
  linarith

lemma num_bound (s q D ℓ K C₄ Cc u ε γ Δ Labs Lsum z : ℝ)
    (hs : 1 ≤ s) (hq0 : 0 < q) (hq1 : q ≤ 1) (hsq : 1 ≤ s * q) (hD : s ^ 2 ≤ D) (hℓ : 1 ≤ ℓ)
    (hK : 0 ≤ K) (hC₄ : 0 ≤ C₄) (hCc : 0 ≤ Cc)
    (hu0 : 0 ≤ u) (hu : u ≤ s ^ 2 / D ^ 2)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 10 * ℓ * s / D ^ 2)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 10 * ℓ * s / D)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 8 * Cc * ℓ ^ 3 / D ^ 2)
    (hL0 : 0 ≤ Labs) (hL : Labs ≤ 6 * ℓ * K * q ^ 2 * s ^ 2)
    (hLs : |Lsum| ≤ 6 * ℓ * K * s * q * ℓ)
    (hz0 : 0 ≤ z) (hz : z ≤ 3 * ℓ) :
    s ^ 2 * (2 * C₄ * 4097 * ℓ ^ 4 / D ^ 2) + u / 2 * z * |Lsum| +
      ((4 * u ^ 2 + 12 * ε) * (4 * ℓ) * (Labs + s ^ 2 * γ) + u / 2 * (4 * ℓ * γ * s ^ 2 + γ * Labs)) +
      2 * Δ * (Labs + s ^ 2 * γ) ≤
    10000 * (1 + C₄ + K + Cc + Cc * K) * ℓ ^ 4 *
      (s ^ 2 * s * q / D ^ 2 + (s ^ 2) ^ 2 * s / (D ^ 2 * D)) := by
  have hD0 : 0 < D := by nlinarith
  set iD := 1 / D with hiD
  have hiD0 : 0 < iD := by positivity
  have hsiD : s ^ 2 * iD ≤ 1 := by
    rw [hiD, mul_one_div, div_le_one hD0]; exact hD
  have e1 : ∀ x : ℝ, x / D ^ 2 = x * iD ^ 2 := fun x => by rw [hiD]; field_simp
  have e2 : ∀ x : ℝ, x / D = x * iD := fun x => by rw [hiD]; field_simp
  have e3 : ∀ x : ℝ, x / (D ^ 2 * D) = x * iD ^ 3 := fun x => by rw [hiD]; field_simp
  simp only [e1, e2, e3] at hu hε hΔ hγ ⊢
  have hR : s ^ 2 * s * q * iD ^ 2 + (s ^ 2) ^ 2 * s * iD ^ 3 = s ^ 3 * q * iD ^ 2 + s ^ 5 * iD ^ 3 := by
    ring
  rw [hR]
  have hε' : ε ≤ 10 * ℓ * s * iD ^ 2 := hε
  have hΔ' : Δ ≤ 8 * Cc * ℓ ^ 3 * iD ^ 2 := hΔ
  have hs1 := S1 s q iD ℓ C₄ hsq hiD0 hℓ hC₄
  have hs2 := S2 s q iD ℓ K u z Lsum hs hq0 hℓ hK hu0 hu hz0 hz hLs
  have hs3 := S3 s q iD ℓ K u ε γ Labs hs hq0 hq1 hiD0 hsiD hℓ hK hu0 hu hε0 hε' hγ0 hγ hL0 hL
  have hs3' := S3' s q iD ℓ K u γ Labs hs hq0 hq1 hiD0 hℓ hK hu0 hu hγ0 hγ hL0 hL
  have hs4 := S4 s q iD ℓ K Cc γ Δ Labs hs hq0 hq1 hiD0 hℓ hK hCc hγ0 hγ hΔ0 hΔ' hL0 hL
  set X := s ^ 3 * q * iD ^ 2 with hX
  set Y := s ^ 5 * iD ^ 3 with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hl4 : 0 ≤ ℓ ^ 4 := by positivity
  have p1 : 0 ≤ C₄ * ℓ ^ 4 * X := by positivity
  have p2 : 0 ≤ K * ℓ ^ 4 * X := by positivity
  have p3 : 0 ≤ K * ℓ ^ 4 * Y := by positivity
  have p4 : 0 ≤ ℓ ^ 4 * X := by positivity
  have p5 : 0 ≤ ℓ ^ 4 * Y := by positivity
  have p6 : 0 ≤ Cc * ℓ ^ 4 * X := by positivity
  have p7 : 0 ≤ Cc * ℓ ^ 4 * Y := by positivity
  have p8 : 0 ≤ Cc * K * ℓ ^ 4 * X := by positivity
  have p9 : 0 ≤ Cc * K * ℓ ^ 4 * Y := by positivity
  have p10 : 0 ≤ C₄ * ℓ ^ 4 * Y := by positivity
  have hfin : 10000 * (1 + C₄ + K + Cc + Cc * K) * ℓ ^ 4 * (X + Y) =
      10000 * (ℓ ^ 4 * X) + 10000 * (ℓ ^ 4 * Y) + 10000 * (C₄ * ℓ ^ 4 * X) +
      10000 * (C₄ * ℓ ^ 4 * Y) + 10000 * (K * ℓ ^ 4 * X) + 10000 * (K * ℓ ^ 4 * Y) +
      10000 * (Cc * ℓ ^ 4 * X) + 10000 * (Cc * ℓ ^ 4 * Y) + 10000 * (Cc * K * ℓ ^ 4 * X) +
      10000 * (Cc * K * ℓ ^ 4 * Y) := by ring
  rw [hfin]
  have q3 : (96 * K + 160 + 2880 * K + 4800) * ℓ ^ 4 * (X + Y) =
      2976 * (K * ℓ ^ 4 * X) + 2976 * (K * ℓ ^ 4 * Y) + 4960 * (ℓ ^ 4 * X) + 4960 * (ℓ ^ 4 * Y) := by
    ring
  have q3' : (20 + 30 * K) * ℓ ^ 4 * Y = 20 * (ℓ ^ 4 * Y) + 30 * (K * ℓ ^ 4 * Y) := by ring
  have q4 : (96 * Cc * K + 160 * Cc) * ℓ ^ 4 * (X + Y) =
      96 * (Cc * K * ℓ ^ 4 * X) + 96 * (Cc * K * ℓ ^ 4 * Y) + 160 * (Cc * ℓ ^ 4 * X) +
      160 * (Cc * ℓ ^ 4 * Y) := by ring
  have q1 : 8194 * C₄ * ℓ ^ 4 * X = 8194 * (C₄ * ℓ ^ 4 * X) := by ring
  have q2 : 9 * K * ℓ ^ 4 * X = 9 * (K * ℓ ^ 4 * X) := by ring
  rw [q3] at hs3; rw [q3'] at hs3'; rw [q4] at hs4; rw [q1] at hs1; rw [q2] at hs2
  linarith
end RBF52num

theorem solution (s q D ℓ K C₄ Cc u ε γ Δ Labs Lsum z : ℝ)
    (hs : 1 ≤ s) (hq0 : 0 < q) (hq1 : q ≤ 1) (hsq : 1 ≤ s * q) (hD : s ^ 2 ≤ D) (hℓ : 1 ≤ ℓ)
    (hK : 0 ≤ K) (hC₄ : 0 ≤ C₄) (hCc : 0 ≤ Cc)
    (hu0 : 0 ≤ u) (hu : u ≤ s ^ 2 / D ^ 2)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 10 * ℓ * s / D ^ 2)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 10 * ℓ * s / D)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 8 * Cc * ℓ ^ 3 / D ^ 2)
    (hL0 : 0 ≤ Labs) (hL : Labs ≤ 6 * ℓ * K * q ^ 2 * s ^ 2)
    (hLs : |Lsum| ≤ 6 * ℓ * K * s * q * ℓ)
    (hz0 : 0 ≤ z) (hz : z ≤ 3 * ℓ) :
    s ^ 2 * (2 * C₄ * 4097 * ℓ ^ 4 / D ^ 2) + u / 2 * z * |Lsum| +
      ((4 * u ^ 2 + 12 * ε) * (4 * ℓ) * (Labs + s ^ 2 * γ) + u / 2 * (4 * ℓ * γ * s ^ 2 + γ * Labs)) +
      2 * Δ * (Labs + s ^ 2 * γ) ≤
    10000 * (1 + C₄ + K + Cc + Cc * K) * ℓ ^ 4 *
      (s ^ 2 * s * q / D ^ 2 + (s ^ 2) ^ 2 * s / (D ^ 2 * D)) :=
  RBF52num.num_bound s q D ℓ K C₄ Cc u ε γ Δ Labs Lsum z hs hq0 hq1 hsq hD hℓ hK hC₄ hCc hu0 hu hε0 hε
    hγ0 hγ hΔ0 hΔ hL0 hL hLs hz0 hz
