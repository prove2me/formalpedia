-- Prove2me | solution 1 for RandomIsetThreshold.Degree.claim_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:55:44.693137+00:00
-- url     : https://prove2.me/submissions/3a5c55ae-91d3-4155-b55d-8ce0b1b28419

import Mathlib
import Definitions.hex_94.hex_58.Def_RandomIsetThreshold_Degree_ResamplingPath
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree.C47
noncomputable def Aval (n r : ℕ) (p : ℝ) : ℝ :=
  (Nat.factorial (r - 2) : ℝ) * Real.log ((n : ℝ) ^ (r - 1) * p) / (-Real.log (1 - p))
lemma exp_cast (r : ℕ) (hr : 2 ≤ r) : (1 / ((r : ℝ) - 1)) = (((r - 1 : ℕ) : ℝ))⁻¹ := by
  rw [Nat.cast_sub (by omega)]; simp
lemma scale_eq (n r : ℕ) (p : unitInterval) :
    scale n r p = (Aval n r p) ^ (1 / ((r : ℝ) - 1)) := rfl
lemma scale_pow (n r : ℕ) (hr : 2 ≤ r) (p : unitInterval) (hA : 0 ≤ Aval n r p) :
    scale n r p ^ (r - 1) = Aval n r p := by
  rw [scale_eq, exp_cast r hr]
  exact Real.rpow_inv_natCast_pow hA (by omega)
lemma scale_nonneg (n r : ℕ) (p : unitInterval) (hA : 0 ≤ Aval n r p) :
    0 ≤ scale n r p := by
  rw [scale_eq]; exact Real.rpow_nonneg hA _
lemma le_scale (n r : ℕ) (hr : 2 ≤ r) (p : unitInterval) (M : ℝ) (hM : 0 ≤ M)
    (h : M ^ (r - 1) ≤ Aval n r p) : M ≤ scale n r p := by
  have hA : 0 ≤ Aval n r p := le_trans (pow_nonneg hM _) h
  rw [scale_eq, exp_cast r hr]
  calc M = (M ^ (r - 1)) ^ (((r - 1 : ℕ) : ℝ))⁻¹ :=
        (Real.pow_rpow_inv_natCast hM (by omega)).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hM _) h (by positivity)
lemma fact_ge_one (r : ℕ) : (1 : ℝ) ≤ (Nat.factorial (r - 2) : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
lemma dense_bound (n r : ℕ) (hr : 2 ≤ r) (hn : 4 ≤ n) (p ξ : ℝ) (hξ : 0 < ξ)
    (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1 - Real.rpow (n : ℝ) (-ξ)) :
    1 / (2 * ξ) ≤ Aval n r p := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hpos : 0 < Real.rpow (n : ℝ) (-ξ) := Real.rpow_pos_of_pos hn0 _
  have h1p : 0 < 1 - p := by linarith
  have h1p' : 1 - p < 1 := by linarith
  have hy : -Real.log (1 - p) ≤ ξ * Real.log n := by
    have : Real.log (Real.rpow (n : ℝ) (-ξ)) ≤ Real.log (1 - p) :=
      Real.log_le_log hpos (by linarith)
    rw [Real.rpow_eq_pow, Real.log_rpow hn0] at this
    linarith
  have hy0 : 0 < -Real.log (1 - p) := by
    have := Real.log_neg h1p h1p'; linarith
  have hns : (n : ℝ) ≤ (n : ℝ) ^ (r - 1) := le_self_pow₀ (by linarith) (by omega)
  have hx : Real.log n / 2 ≤ Real.log ((n : ℝ) ^ (r - 1) * p) := by
    have h2 : (n : ℝ) / 2 ≤ (n : ℝ) ^ (r - 1) * p := by nlinarith
    have h3 : Real.log ((n : ℝ) / 2) ≤ Real.log ((n : ℝ) ^ (r - 1) * p) :=
      Real.log_le_log (by linarith) h2
    have h4 : Real.log ((n : ℝ) / 2) = Real.log n - Real.log 2 :=
      Real.log_div (by linarith) (by norm_num)
    have h5 : Real.log 4 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
    have h6 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hF := fact_ge_one r
  unfold Aval
  rw [le_div_iff₀ hy0]
  have hxx : 0 ≤ Real.log ((n : ℝ) ^ (r - 1) * p) := le_trans (by positivity) hx
  calc 1 / (2 * ξ) * -Real.log (1 - p) ≤ 1 / (2 * ξ) * (ξ * Real.log n) := by
        apply mul_le_mul_of_nonneg_left hy; positivity
    _ = Real.log n / 2 := by field_simp
    _ ≤ Real.log ((n : ℝ) ^ (r - 1) * p) := hx
    _ ≤ _ := le_mul_of_one_le_left hxx hF
lemma sparse_bound1 (n r : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hx : 0 ≤ Real.log ((n : ℝ) ^ (r - 1) * p)) :
    Real.log ((n : ℝ) ^ (r - 1) * p) / (2 * p) ≤ Aval n r p := by
  have h1p : 0 < 1 - p := by linarith
  have hy : -Real.log (1 - p) ≤ 2 * p := by
    have := Real.one_sub_inv_le_log_of_pos h1p
    have h2 : p / (1 - p) ≤ 2 * p := by
      rw [div_le_iff₀ h1p]; nlinarith
    have h3 : 1 - (1 - p)⁻¹ = -(p / (1 - p)) := by field_simp; ring
    linarith
  have hy0 : 0 < -Real.log (1 - p) := by
    have := Real.log_neg h1p (by linarith); linarith
  have hF := fact_ge_one (r)
  unfold Aval
  calc Real.log ((n : ℝ) ^ (r - 1) * p) / (2 * p)
      ≤ Real.log ((n : ℝ) ^ (r - 1) * p) / (-Real.log (1 - p)) :=
        div_le_div_of_nonneg_left hx hy0 hy
    _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hy0.le
        exact le_mul_of_one_le_left hx hF
lemma sparse_bound2 (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hx : 1 ≤ Real.log ((n : ℝ) ^ (r - 1) * p)) :
    Real.log n / 2 ≤ Aval n r p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set x := Real.log ((n : ℝ) ^ (r - 1) * p) with hxdef
  have hA := sparse_bound1 n r p hp0 hp1 (by linarith)
  refine le_trans ?_ hA
  have key : Real.log n ≤ x / p := by
    have hlp : Real.log (1 / p) ≤ 1 / p - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hsum : x + Real.log (1 / p) = (r - 1 : ℕ) * Real.log n := by
      rw [hxdef, ← Real.log_mul (by positivity) (by positivity)]
      rw [show (n : ℝ) ^ (r - 1) * p * (1 / p) = (n : ℝ) ^ (r - 1) by field_simp]
      rw [Real.log_pow]
    have hr1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have h1 : x / p = x + x * (1 / p - 1) := by field_simp; ring
    have h2 : 1 / p - 1 ≤ x * (1 / p - 1) := by
      have : 0 ≤ 1 / p - 1 := by
        rw [sub_nonneg, le_div_iff₀ hp0]; linarith
      nlinarith
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  have : x / p * p = x := by field_simp
  nlinarith
end RandomIsetThreshold.Degree.C47
namespace RandomIsetThreshold.Degree.C47
lemma pos_of_regime' (n r : ℕ) (hn : 1 ≤ n) (p : unitInterval) (d ξ : ℝ) (hd : 0 < d)
    (h : Regime n r p d ξ) : 0 < (p : ℝ) ∧ d ≤ (n : ℝ) ^ (r - 1) * p := by
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (r - 1) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have h1 := h.1
  rw [div_le_iff₀ hn0] at h1
  refine ⟨?_, by linarith⟩
  by_contra hc
  push Not at hc
  nlinarith
lemma pLr_ge (r : ℕ) (hr : 2 ≤ r) (B : ℝ) (hB : 2 ≤ B) (ξ : ℝ) (hξ : 0 < ξ)
    (hξ0 : ξ ≤ 1 / (4 * B)) (n : ℕ) (hn : 4 ≤ n)
    (hn2 : Real.exp (2 * (2 * B) ^ (r - 1)) ≤ n) (p : unitInterval)
    (h : Regime n r p (Real.exp 1) ξ) :
    B ≤ (p : ℝ) * scale n r p ^ r := by
  obtain ⟨hp0, hpx⟩ := pos_of_regime' n r (by omega) p (Real.exp 1) ξ (Real.exp_pos 1) h
  have hpow : scale n r p ^ r = scale n r p ^ (r - 1) * scale n r p := by
    rw [← pow_succ]; congr 1; omega
  rcases le_or_gt (p : ℝ) (1 / 2) with hp | hp
  · have hx : 1 ≤ Real.log ((n : ℝ) ^ (r - 1) * p) := by
      have := Real.log_le_log (Real.exp_pos _) hpx
      rwa [Real.log_exp] at this
    have h1 := sparse_bound1 n r p hp0 hp (by linarith)
    have h2 := sparse_bound2 n r hr (by omega) p hp0 hp hx
    have hA0 : 0 ≤ Aval n r p := le_trans (by positivity) h1
    have hlogn : 2 * (2 * B) ^ (r - 1) ≤ Real.log n := by
      have := Real.log_le_log (Real.exp_pos _) hn2
      rwa [Real.log_exp] at this
    have hL : 2 * B ≤ scale n r p := le_scale n r hr p _ (by linarith) (by linarith)
    have hpA : 1 / 2 ≤ (p : ℝ) * Aval n r p := by
      have e1 : (p : ℝ) * (Real.log ((n : ℝ) ^ (r - 1) * p) / (2 * p)) =
          Real.log ((n : ℝ) ^ (r - 1) * p) / 2 := by field_simp
      nlinarith
    rw [hpow, scale_pow n r hr p hA0]
    nlinarith
  · have hA := dense_bound n r hr hn p ξ hξ hp.le h.2
    have hB0 : 0 < B := by linarith
    have h4 : 2 * B ≤ 1 / (2 * ξ) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hξ0
      linarith
    have hA0 : 0 ≤ Aval n r p := by linarith
    have hL : 1 ≤ scale n r p := le_scale n r hr p 1 (by norm_num) (by rw [one_pow]; linarith)
    rw [hpow, scale_pow n r hr p hA0]
    have : (p : ℝ) * Aval n r p ≤ (p : ℝ) * (Aval n r p * scale n r p) := by
      apply mul_le_mul_of_nonneg_left _ hp0.le
      exact le_mul_of_one_le_right hA0 hL
    nlinarith
end RandomIsetThreshold.Degree.C47
open RandomIsetThreshold.Degree RandomIsetThreshold.Degree.C47 in
theorem solution
(r : ℕ) (hr : 2 ≤ r) (κ : ℝ) (hκ : 0 < κ ∧ κ < 1 / Real.exp 1) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ (ξ : ℝ), 0 < ξ → ξ ≤ ξ₀ → ∀ n : ℕ, n₀ ≤ n →
      ∀ p : unitInterval, Regime n r p (Real.exp 1) ξ →
        noiseRate n r p κ ≤ 1 / 2 := by
  obtain ⟨hκ0, hκ1⟩ := hκ
  have hlk : 1 < Real.log (1 / κ) := by
    have h : Real.exp 1 < 1 / κ := by
      rw [lt_div_iff₀ hκ0]; rw [lt_div_iff₀ (Real.exp_pos 1)] at hκ1; linarith
    have := Real.log_lt_log (Real.exp_pos 1) h
    rwa [Real.log_exp] at this
  set B := 2 * Real.log (1 / κ) with hBdef
  have hB : 2 ≤ B := by linarith
  refine ⟨1 / (4 * B), by positivity, max 4 ⌈Real.exp (2 * (2 * B) ^ (r - 1))⌉₊,
    by positivity, ?_⟩
  intro ξ hξ hξ0 n hn p hreg
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : Real.exp (2 * (2 * B) ^ (r - 1)) ≤ n :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have key := pLr_ge r hr B hB ξ hξ hξ0 n hn4 hn2 p hreg
  unfold noiseRate
  rw [div_le_iff₀ (by linarith)]
  linarith
