-- Prove2me | solution 1 for RGGThreshold.rbt_f2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:16.034035+00:00
-- url     : https://prove2.me/submissions/fdd742d6-18f5-4e8f-93b6-631a0ebf74e6

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf
import Theorems.hex_3a.hex_b7.Thm_RGGThreshold_rbf52_zp
import Theorems.hex_0b.hex_5c.Thm_RGGThreshold_rbh_m1
import Theorems.hex_60.hex_d0.Thm_RGGThreshold_rbh_m2
import Theorems.hex_77.hex_86.Thm_RGGThreshold_rbh_s
open MeasureTheory
namespace RBH
open RGGThreshold
noncomputable def E1v (C₁ : ℝ) (B₁ n d : ℕ) : ℝ :=
  C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * n / (d * Real.sqrt d)
noncomputable def E2v (C₁ : ℝ) (B₁ n d : ℕ) : ℝ :=
  C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * Real.sqrt n / (d * Real.sqrt d)
lemma log_le_sqrt_mul (x : ℝ) (hx : 0 < x) (k : ℕ) (hk : 0 < k) :
    Real.log x ≤ k * x ^ (1 / (k : ℝ)) := by
  have hy : 0 < x ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ (1 / (k : ℝ))) ≤ x ^ (1 / (k : ℝ)) - 1 := Real.log_le_sub_one_of_pos hy
  rw [Real.log_rpow hx] at h1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : Real.log x = k * (1 / (k : ℝ) * Real.log x) := by field_simp
  rw [this]
  nlinarith
lemma logd_le (k : ℕ) (n d : ℝ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    Real.log d ^ k ≤ (8 * Real.log n) ^ k + (4 * k) ^ k * Real.sqrt d / n ^ 2 := by
  have hLd : 0 ≤ Real.log d := Real.log_nonneg hd
  have hLn : 0 ≤ Real.log n := Real.log_nonneg hn
  have hn0 : 0 < n := by linarith
  have hd0 : 0 < d := by linarith
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp; positivity
  by_cases hcase : d ≤ n ^ 8
  · have : Real.log d ≤ 8 * Real.log n := by
      have := Real.log_le_log hd0 hcase
      rw [Real.log_pow] at this; push_cast at this; linarith
    have h1 : Real.log d ^ k ≤ (8 * Real.log n) ^ k := pow_le_pow_left₀ hLd this k
    have : 0 ≤ (4 * (k : ℝ)) ^ k * Real.sqrt d / n ^ 2 := by positivity
    linarith
  · push Not at hcase
    have h4k : 0 < 4 * k := by omega
    have hl := log_le_sqrt_mul d hd0 (4 * k) h4k
    push_cast at hl
    have hpow : Real.log d ^ k ≤ ((4 * k : ℝ) * d ^ (1 / (4 * k : ℝ))) ^ k :=
      pow_le_pow_left₀ hLd hl k
    have hq : ((4 * k : ℝ) * d ^ (1 / (4 * k : ℝ))) ^ k = (4 * k : ℝ) ^ k * d ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (d ^ (1 / (4 * k : ℝ))), ← Real.rpow_mul hd0.le]
      congr 2
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp
    have hd14 : 0 < d ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hd0 _
    have hn2 : n ^ 2 ≤ d ^ (1 / 4 : ℝ) := by
      have h8 : (n ^ 2) ^ (4 : ℝ) ≤ d := by
        have : (n ^ 2) ^ (4 : ℝ) = n ^ 8 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
        rw [this]; exact hcase.le
      have := Real.rpow_le_rpow (by positivity) h8 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
        Real.rpow_one] at this
    have hsq : d ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) = Real.sqrt d := by
      rw [← Real.rpow_add hd0, Real.sqrt_eq_rpow]; norm_num
    have hkey : d ^ (1 / 4 : ℝ) ≤ Real.sqrt d / n ^ 2 := by
      rw [le_div_iff₀ (by positivity), ← hsq]
      exact mul_le_mul_of_nonneg_left hn2 hd14.le
    have : Real.log d ^ k ≤ (4 * k : ℝ) ^ k * (Real.sqrt d / n ^ 2) := by
      rw [hq] at hpow
      exact le_trans hpow (mul_le_mul_of_nonneg_left hkey (by positivity))
    have h8 : 0 ≤ (8 * Real.log n) ^ k := by positivity
    rw [mul_div_assoc]
    linarith
structure Sc (K Q C₁ : ℝ) (B₁ n d : ℕ) (s t q ℓ P P0 : ℝ) : Prop where
  hs : 1 ≤ s
  ht : 0 < t
  hst : s ^ 2 * t ≤ 1
  hq0 : 0 ≤ q
  hq1 : q ≤ 1
  hℓ : 1 ≤ ℓ
  hr1 : 10 * s * ℓ * t ≤ 1
  hK : 0 ≤ K
  hQ0 : 0 ≤ Q
  hC : 0 ≤ C₁
  hQP : Q ≤ P
  hKP : K + 2 ≤ P
  hℓP : ℓ ≤ P
  hP0P : P0 ≤ P
  hP1 : 1 ≤ P
  hn : (n : ℝ) = s ^ 2
  hd : Real.sqrt d = 1 / t
  hd' : (d : ℝ) = 1 / t ^ 2
  hsnl : Real.sqrt (n * Real.log n) = s * ℓ
  hspnl : Real.sqrt (q ^ 2 * n * Real.log n) = q * s * ℓ
  hsp2 : Real.sqrt ((q ^ 2) ^ 2 * n * Real.log n) = q ^ 2 * s * ℓ
  hE1 : E1v C₁ B₁ n d ≤ P0 * (s ^ 2 * t ^ 3 + t ^ 2)
  hE2 : E2v C₁ B₁ n d * s ≤ P0 * (s ^ 2 * t ^ 3 + t ^ 2)
lemma log_ge_one {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith
lemma range_facts (C : ℝ) (B : ℕ) (n : ℕ) (p : ℝ) (d : ℕ) (hn : 3 ≤ n)
    (hR : RbtRange C B n p d) :
    0 < p ∧ p ≤ 1 / 3 ∧ 1 ≤ (n : ℝ) * p ^ 5 ∧
      C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d ∧ (n : ℝ) ^ 12 ≤ (d : ℝ) ^ 5 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hR
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL1 : 1 ≤ Real.log n := log_ge_one hn
  have hr : (0 : ℝ) < (n : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have hp0 : 0 < p := lt_of_lt_of_le (mul_pos hr (by positivity)) h1
  have hr5 : ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 5 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    exact Real.rpow_neg_one _
  have hp5 : (n : ℝ)⁻¹ * Real.log n ^ (5 * B) ≤ p ^ 5 := by
    have := pow_le_pow_left₀ (by positivity) h1 5
    rw [mul_pow, hr5, ← pow_mul, mul_comm B 5] at this
    exact this
  have hnp : Real.log n ^ (5 * B) ≤ (n : ℝ) * p ^ 5 := by
    have := mul_le_mul_of_nonneg_left hp5 hn0.le
    rw [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at this
    exact this
  have hd5 : (n : ℝ) ^ 12 ≤ (d : ℝ) ^ 5 := by
    have := pow_le_pow_left₀ (by positivity) h4 5
    rw [← Real.rpow_natCast ((n : ℝ) ^ (12 / 5 : ℝ)), ← Real.rpow_mul hn0.le] at this
    norm_num at this
    exact_mod_cast this
  exact ⟨hp0, h2, le_trans (one_le_pow₀ hL1) hnp, h3, hd5⟩
lemma zp_le_Q (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (hnp : 1 ≤ (n : ℝ) * p) :
    zp p + 1 ≤ Real.log n + 3 := by
  obtain ⟨-, h2, -⟩ := rbf52_zp p hp0 hp1
  have hn0 : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).lt_or_eq with h | h
    · exact h
    · rw [← h] at hnp; linarith
  have h1p : 1 / p ≤ n := by rw [div_le_iff₀ hp0]; linarith
  have hlog : Real.log (1 / p) ≤ Real.log n := Real.log_le_log (by positivity) h1p
  have hL0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hs : Real.sqrt (2 * Real.log (1 / p)) ≤ Real.log n + 1 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith
lemma rpow_three_halves (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]
lemma rpow_five_halves (x : ℝ) (hx : 0 ≤ x) : x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
  rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_two,
    Real.sqrt_eq_rpow]
lemma Rerr_eq (n d : ℕ) (p : ℝ) (hp : 0 ≤ p) :
    Rerr n d p = n * Real.sqrt n * Real.sqrt p / d +
      ((n : ℝ) ^ 3 * p ^ 2 + (n : ℝ) ^ 2 * Real.sqrt n) / (d * Real.sqrt d) +
      (n : ℝ) ^ 4 * p ^ 2 / (d : ℝ) ^ 2 := by
  unfold Rerr
  rw [rpow_three_halves _ (Nat.cast_nonneg n), rpow_five_halves _ (Nat.cast_nonneg n),
    rpow_three_halves _ (Nat.cast_nonneg d), ← Real.sqrt_eq_rpow]
lemma sqrt_one_le {x : ℝ} (h : 1 ≤ x) : 1 ≤ Real.sqrt x := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h
lemma le_sqrt_of_sq {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ x) : a ≤ Real.sqrt x := by
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha] at this
lemma mk_sc (K C₁ : ℝ) (hK : 0 < K) (hC₁ : 0 < C₁) (B₁ n d : ℕ) (p A : ℝ)
    (hAdef : A = K + 4 + C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁))
    (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (hd0 : (0 : ℝ) < d)
    (hn2d : (n : ℝ) ^ 2 ≤ d) (h100 : 10 ^ 2 * ((n : ℝ) * Real.log n) ≤ d) :
    Sc K (Real.log n + 3) C₁ B₁ n d (Real.sqrt n) (1 / Real.sqrt d) (Real.sqrt p)
      (Real.sqrt (Real.log n)) (A * Real.log n ^ (2 * B₁ + 1))
      (C₁ * Real.log n ^ B₁ * ((8 * Real.log n) ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL1 : 1 ≤ Real.log n := log_ge_one hn
  have hL0 : 0 ≤ Real.log n := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hd1 : (1 : ℝ) ≤ d := le_trans (by nlinarith) hn2d
  have hA4 : 4 ≤ A := by
    rw [hAdef]; have : 0 ≤ C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) := by positivity
    linarith
  have hA0 : 0 ≤ A := by linarith
  have hLB : 1 ≤ Real.log n ^ B₁ := one_le_pow₀ hL1
  have hLP : Real.log n ≤ Real.log n ^ (2 * B₁ + 1) := le_self_pow₀ hL1 (by omega)
  have hP1 : 1 ≤ A * Real.log n ^ (2 * B₁ + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hL1)
  have hLP' : Real.log n ≤ A * Real.log n ^ (2 * B₁ + 1) :=
    le_trans hLP (le_mul_of_one_le_left (by positivity) (by linarith))
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hsnl : Real.sqrt (n * Real.log n) = Real.sqrt n * Real.sqrt (Real.log n) :=
    Real.sqrt_mul hn0.le _
  have h10 : 10 * Real.sqrt (n * Real.log n) ≤ Real.sqrt d := by
    have := Real.sqrt_le_sqrt h100
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at this
  have ht2 : (1 / Real.sqrt d) ^ 2 = 1 / d := by rw [div_pow, one_pow, Real.sq_sqrt hd0.le]
  have ht3 : (1 / Real.sqrt d) ^ 3 = 1 / (d * Real.sqrt d) := by
    rw [div_pow, one_pow, pow_succ, Real.sq_sqrt hd0.le]
  have hu : Real.sqrt n ^ 2 * (1 / Real.sqrt d) ^ 3 = n / (d * Real.sqrt d) := by
    rw [hs2, ht3]; ring
  have hE1 : E1v C₁ B₁ n d ≤ C₁ * Real.log n ^ B₁ * ((8 * Real.log n) ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) *
      (Real.sqrt n ^ 2 * (1 / Real.sqrt d) ^ 3 + (1 / Real.sqrt d) ^ 2) := by
    have hX := logd_le B₁ n d hn1 hd1
    have hkey : Real.sqrt d / (n : ℝ) ^ 2 * (n / (d * Real.sqrt d)) ≤ 1 / d := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hd0]
      calc Real.sqrt d * n * d = Real.sqrt d * n * d * 1 := by ring
        _ ≤ Real.sqrt d * n * d * n := mul_le_mul_of_nonneg_left hn1 (by positivity)
        _ = 1 * ((n : ℝ) ^ 2 * (d * Real.sqrt d)) := by ring
    have hc : 0 ≤ C₁ * Real.log n ^ B₁ := by positivity
    have hu0 : 0 ≤ (n : ℝ) / (d * Real.sqrt d) := by positivity
    rw [hu, ht2]
    have e1 : E1v C₁ B₁ n d = C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * (n / (d * Real.sqrt d)) := by
      unfold E1v; ring
    rw [e1]
    have s1 : C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * (n / (d * Real.sqrt d)) ≤
        C₁ * Real.log n ^ B₁ * ((8 * Real.log n) ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁ * Real.sqrt d / n ^ 2) *
          (n / (d * Real.sqrt d)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hc) hu0
    have s2 : C₁ * Real.log n ^ B₁ * ((8 * Real.log n) ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁ * Real.sqrt d / n ^ 2) *
          (n / (d * Real.sqrt d)) = C₁ * Real.log n ^ B₁ * (8 * Real.log n) ^ B₁ * (n / (d * Real.sqrt d)) +
          C₁ * Real.log n ^ B₁ * (4 * (B₁ : ℝ)) ^ B₁ *
            (Real.sqrt d / (n : ℝ) ^ 2 * (n / (d * Real.sqrt d))) := by ring
    have s3 : C₁ * Real.log n ^ B₁ * (4 * (B₁ : ℝ)) ^ B₁ *
            (Real.sqrt d / (n : ℝ) ^ 2 * (n / (d * Real.sqrt d))) ≤
        C₁ * Real.log n ^ B₁ * (4 * (B₁ : ℝ)) ^ B₁ * (1 / d) :=
      mul_le_mul_of_nonneg_left hkey (by positivity)
    have s4 : 0 ≤ C₁ * Real.log n ^ B₁ * (8 * Real.log n) ^ B₁ * (1 / d) := by positivity
    have s5 : 0 ≤ C₁ * Real.log n ^ B₁ * (4 * (B₁ : ℝ)) ^ B₁ * (n / (d * Real.sqrt d)) := by positivity
    have s6 : C₁ * Real.log n ^ B₁ * ((8 * Real.log n) ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) *
        (n / (d * Real.sqrt d) + 1 / d) =
        C₁ * Real.log n ^ B₁ * (8 * Real.log n) ^ B₁ * (n / (d * Real.sqrt d)) +
          C₁ * Real.log n ^ B₁ * (4 * (B₁ : ℝ)) ^ B₁ * (1 / d) +
          (C₁ * Real.log n ^ B₁ * (8 * Real.log n) ^ B₁ * (1 / d) +
            C₁ * Real.log n ^ B₁ * (4 * (B₁ : ℝ)) ^ B₁ * (n / (d * Real.sqrt d))) := by ring
    linarith
  have hE2 : E2v C₁ B₁ n d * Real.sqrt n = E1v C₁ B₁ n d := by
    have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    calc E2v C₁ B₁ n d * Real.sqrt n = C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ *
          (Real.sqrt n * Real.sqrt n) / (d * Real.sqrt d) := by unfold E2v; ring
      _ = E1v C₁ B₁ n d := by rw [hss]; unfold E1v; ring
  refine
    { hs := sqrt_one_le hn1
      ht := one_div_pos.mpr hsd
      hst := ?_
      hq0 := Real.sqrt_nonneg _
      hq1 := ?_
      hℓ := sqrt_one_le hL1
      hr1 := ?_
      hK := hK.le
      hQ0 := by linarith
      hC := hC₁.le
      hQP := ?_
      hKP := ?_
      hℓP := ?_
      hP0P := ?_
      hP1 := hP1
      hn := hs2.symm
      hd := (one_div_one_div _).symm
      hd' := by rw [ht2, one_div_one_div]
      hsnl := hsnl
      hspnl := ?_
      hsp2 := ?_
      hE1 := hE1
      hE2 := by rw [hE2]; exact hE1 }
  · rw [hs2, mul_one_div, div_le_one hsd]
    exact le_sqrt_of_sq hn0.le hn2d
  · rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  · rw [show 10 * Real.sqrt n * Real.sqrt (Real.log n) * (1 / Real.sqrt d) =
      10 * Real.sqrt (n * Real.log n) / Real.sqrt d by rw [hsnl]; ring, div_le_one hsd]
    exact h10
  · calc Real.log n + 3 ≤ A * Real.log n := by nlinarith
      _ ≤ A * Real.log n ^ (2 * B₁ + 1) := mul_le_mul_of_nonneg_left hLP hA0
  · have : K + 2 ≤ A := by
      rw [hAdef]; have : 0 ≤ C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) := by positivity
      linarith
    exact le_trans this (le_mul_of_one_le_right hA0 (one_le_pow₀ hL1))
  · refine le_trans ?_ hLP'
    calc Real.sqrt (Real.log n) ≤ Real.sqrt (Real.log n ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.log n := Real.sqrt_sq hL0
  · have h4 : (4 * (B₁ : ℝ)) ^ B₁ ≤ (4 * (B₁ : ℝ)) ^ B₁ * Real.log n ^ B₁ :=
      le_mul_of_one_le_right (by positivity) hLB
    have hCA : C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) ≤ A := by rw [hAdef]; linarith
    calc C₁ * Real.log n ^ B₁ * ((8 * Real.log n) ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)
        ≤ C₁ * Real.log n ^ B₁ * (8 ^ B₁ * Real.log n ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁ * Real.log n ^ B₁) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) * Real.log n ^ (2 * B₁) := by ring
      _ ≤ A * Real.log n ^ (2 * B₁) := mul_le_mul_of_nonneg_right hCA (by positivity)
      _ ≤ A * Real.log n ^ (2 * B₁ + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) hA0
  · rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _)]
  · rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
lemma X_le_Rerr (n d : ℕ) (p : ℝ) (hn0 : (0 : ℝ) < n) (hp0 : 0 < p) (hd0 : (0 : ℝ) < d) :
    Real.sqrt n ^ 3 * (1 / Real.sqrt d) ^ 2 * Real.sqrt p +
        Real.sqrt n ^ 5 * (1 / Real.sqrt d) ^ 3 +
        Real.sqrt n ^ 6 * (1 / Real.sqrt d) ^ 3 * Real.sqrt p ^ 4 ≤ Rerr n d p := by
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hq2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  have ht2 : (1 / Real.sqrt d) ^ 2 = 1 / d := by rw [div_pow, one_pow, Real.sq_sqrt hd0.le]
  have ht3 : (1 / Real.sqrt d) ^ 3 = 1 / (d * Real.sqrt d) := by
    rw [div_pow, one_pow, pow_succ, Real.sq_sqrt hd0.le]
  rw [Rerr_eq n d p hp0.le]
  have e1 : Real.sqrt n ^ 3 * (1 / Real.sqrt d) ^ 2 * Real.sqrt p =
      n * Real.sqrt n * Real.sqrt p / d := by
    rw [show Real.sqrt n ^ 3 = Real.sqrt n ^ 2 * Real.sqrt n by ring, hs2, ht2]; ring
  have e2 : Real.sqrt n ^ 5 * (1 / Real.sqrt d) ^ 3 +
      Real.sqrt n ^ 6 * (1 / Real.sqrt d) ^ 3 * Real.sqrt p ^ 4 =
      ((n : ℝ) ^ 3 * p ^ 2 + (n : ℝ) ^ 2 * Real.sqrt n) / (d * Real.sqrt d) := by
    rw [show Real.sqrt n ^ 5 = (Real.sqrt n ^ 2) ^ 2 * Real.sqrt n by ring,
      show Real.sqrt n ^ 6 = (Real.sqrt n ^ 2) ^ 3 by ring,
      show Real.sqrt p ^ 4 = (Real.sqrt p ^ 2) ^ 2 by ring, hs2, hq2, ht3]; ring
  have h3 : 0 ≤ (n : ℝ) ^ 4 * p ^ 2 / (d : ℝ) ^ 2 := by positivity
  linarith
theorem rbh_final_par : ∀ K : ℝ, 0 < K → ∀ C₁ : ℝ, 0 < C₁ → ∀ B₁ : ℕ,
    ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ (p : ℝ) (d : ℕ), RbtRange C B n p d →
    ∀ (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ),
    RbtHyp K C₁ B₁ p d H v W m e f →
    qfHalfVar (rbtM p d H v W) m e - qfMeanY (rbtKap p d H v W) e ≤
      rbtT3 p H v / d + C * Real.log n ^ B * Rerr n d p := by
  intro K hK C₁ hC₁ B₁
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = K + 4 + C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) := ⟨_, rfl⟩
  have hA4 : 4 ≤ A := by
    rw [hAdef]; have : 0 ≤ C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) := by positivity
    linarith
  have hA30 : 1 ≤ A ^ 30 := one_le_pow₀ (by linarith)
  refine ⟨10 ^ 15 * A ^ 30, 30 * (2 * B₁ + 1), 3, by positivity, ?_⟩
  intro n hn p d hR H v W m e f hyp
  obtain ⟨hp0, hp1, hnp5, hD, hd5⟩ := range_facts _ _ n p d hn hR
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL1 : 1 ≤ Real.log n := log_ge_one hn
  have hL0 : 0 ≤ Real.log n := by linarith
  have hp1' : p ≤ 1 := by linarith
  have hnp : 1 ≤ (n : ℝ) * p := by
    have : p ^ 5 ≤ p := by
      calc p ^ 5 = p * p ^ 4 := by ring
        _ ≤ p * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hp0.le hp1') hp0.le
        _ = p := by ring
    exact le_trans hnp5 (mul_le_mul_of_nonneg_left this hn0.le)
  have hn2d : (n : ℝ) ^ 2 ≤ d := by
    have h10 : ((n : ℝ) ^ 2) ^ 5 ≤ (d : ℝ) ^ 5 := by
      calc ((n : ℝ) ^ 2) ^ 5 = (n : ℝ) ^ 10 * 1 := by ring
        _ ≤ (n : ℝ) ^ 10 * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hn1) (by positivity)
        _ = (n : ℝ) ^ 12 := by ring
        _ ≤ (d : ℝ) ^ 5 := hd5
    exact (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) (by norm_num)).mp h10
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hn2d
  have hdN : 0 < d := by exact_mod_cast hd0
  have h100 : 10 ^ 2 * ((n : ℝ) * Real.log n) ≤ d := by
    have hC100 : (10 : ℝ) ^ 2 ≤ 10 ^ 15 * A ^ 30 := by nlinarith
    have hLB : Real.log n ≤ Real.log n ^ (30 * (2 * B₁ + 1)) := le_self_pow₀ hL1 (by omega)
    refine le_trans ?_ hD
    calc 10 ^ 2 * ((n : ℝ) * Real.log n) = 10 ^ 2 * ((n : ℝ) * 1) * Real.log n := by ring
      _ ≤ 10 ^ 15 * A ^ 30 * ((n : ℝ) * ((n : ℝ) * p)) * Real.log n ^ (30 * (2 * B₁ + 1)) := by
          gcongr
      _ = 10 ^ 15 * A ^ 30 * (n : ℝ) ^ 2 * p * Real.log n ^ (30 * (2 * B₁ + 1)) := by ring
  have hsc := mk_sc K C₁ hK hC₁ B₁ n d p A hAdef hn hp0 hp1 hd0 hn2d h100
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hr1 : Real.sqrt d * (10 * Real.sqrt (n * Real.log n) / d) ≤ 1 := by
    have h10 : 10 * Real.sqrt (n * Real.log n) ≤ Real.sqrt d := by
      have := Real.sqrt_le_sqrt h100
      rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at this
    calc Real.sqrt d * (10 * Real.sqrt (n * Real.log n) / d) ≤ Real.sqrt d * (Real.sqrt d / d) := by
          gcongr
      _ = 1 := by rw [← mul_div_assoc, Real.mul_self_sqrt hd0.le, div_self hd0.ne']
  have hnl : 1 ≤ (n : ℝ) * Real.log n := one_le_mul_of_one_le_of_one_le hn1 hL1
  have hzQ := zp_le_Q n p hp0 hp1 hnp
  have hM1 := rbh_m1 K C₁ B₁ n p d H v W m e f (Real.log n + 3) hK.le hp0 hp1 hzQ hyp hC₁.le hr1
    hnl hdN
  have hM2 := rbh_m2 K C₁ B₁ n p d H v W m e f (Real.log n + 3) hK.le hp0 hp1 hzQ hyp hC₁.le hr1
    hnl hdN
  have herr := rbh_s K (Real.log n + 3) C₁ B₁ n d _ _ _ _ _ _ hsc.hs hsc.ht hsc.hst hsc.hq0 hsc.hq1
    hsc.hℓ hsc.hr1 hsc.hK hsc.hQ0 hsc.hC hsc.hQP hsc.hKP hsc.hℓP hsc.hP0P hsc.hP1 hsc.hn hsc.hd
    hsc.hd' hsc.hsnl hsc.hspnl hsc.hsp2 hsc.hE1 hsc.hE2
  rw [Real.sq_sqrt hp0.le] at herr
  have hX := X_le_Rerr n d p hn0 hp0 hd0
  have hPow : (A * Real.log n ^ (2 * B₁ + 1)) ^ 30 = A ^ 30 * Real.log n ^ (30 * (2 * B₁ + 1)) := by
    rw [mul_pow, ← pow_mul, mul_comm (2 * B₁ + 1) 30]
  have hfin : 10 ^ 15 * (A ^ 30 * Real.log n ^ (30 * (2 * B₁ + 1))) *
      (Real.sqrt n ^ 3 * (1 / Real.sqrt d) ^ 2 * Real.sqrt p +
        Real.sqrt n ^ 5 * (1 / Real.sqrt d) ^ 3 +
        Real.sqrt n ^ 6 * (1 / Real.sqrt d) ^ 3 * Real.sqrt p ^ 4) ≤
      10 ^ 15 * A ^ 30 * Real.log n ^ (30 * (2 * B₁ + 1)) * Rerr n d p := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hX (by positivity)
  rw [hPow] at herr
  have h4 := add_le_add (le_refl (rbtT3 p H v / d)) (le_trans herr hfin)
  exact le_trans hM1 (le_trans (add_le_add (le_refl _) hM2) ((add_left_comm _ _ _).trans_le h4))
end RBH
open RBH RGGThreshold in
theorem solution : ∀ K : ℝ, 0 < K → ∀ C₁ : ℝ, 0 < C₁ → ∀ B₁ : ℕ,
    ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ (p : ℝ) (d : ℕ), RbtRange C B n p d →
    ∀ (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ),
    RbtHyp K C₁ B₁ p d H v W m e f →
    qfHalfVar (rbtM p d H v W) m e - qfMeanY (rbtKap p d H v W) e ≤
      rbtT3 p H v / d + C * Real.log n ^ B * Rerr n d p := RBH.rbh_final_par
