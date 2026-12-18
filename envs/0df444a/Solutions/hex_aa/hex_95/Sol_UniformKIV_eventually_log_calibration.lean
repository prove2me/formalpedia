-- Prove2me | solution 1 for UniformKIV.eventually_log_calibration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:34:21.23486+00:00
-- url     : https://prove2.me/submissions/92dd699b-4a3c-4ccf-8f56-76d2a146604c

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter
theorem solution (B Δ L : ℕ → ℝ) (a K : ℝ) (ha : 0 < a) (hK : 0 < K)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (hb : ∀ᶠ n in atTop, B n / L n ≤ K * (n : ℝ) ^ (-a))
    (hd : ∀ᶠ n in atTop, Δ n / L n ≤ K * (n : ℝ) ^ (-a)) :
    ∀ᶠ n : ℕ in atTop, 0 < L n - Δ n ∧
      (Δ n + B n) / (L n - Δ n) ≤ 1 / Real.log n ∧ 1 / Real.log n ≤ 1/2 := by
  have hlog := ((isLittleO_log_rpow_atTop ha).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (show 0 < (4*K)⁻¹ by positivity)
  have hlarge := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hL, hb, hd, hlog, hlarge, eventually_ge_atTop (1 : ℕ)] with n hl b d logb lg hn
  change 2 ≤ Real.log n at lg
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp := Real.rpow_pos_of_pos hn' a
  change ‖Real.log n‖ ≤ (4*K)⁻¹ * ‖(n:ℝ)^a‖ at logb
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), Real.norm_eq_abs, abs_of_pos hp] at logb
  have hk : 0 < 4*K := by positivity
  have hm : 4*K * Real.log n ≤ (n:ℝ)^a := by
    rw [inv_mul_eq_div, le_div_iff₀ hk] at logb
    linarith
  rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, div_le_div_iff₀ hl hp] at b d
  have hhalf : Δ n ≤ L n / 2 := by
    have h2 : 2*K ≤ (n:ℝ)^a := by nlinarith [mul_nonneg hK.le (sub_nonneg.mpr lg)]
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) hp, mul_nonneg hl.le (sub_nonneg.mpr h2)]
  have hden : 0 < L n - Δ n := by linarith
  refine ⟨hden, (div_le_div_iff₀ hden (by linarith)).2 ?_, (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith)⟩
  have hsum : (Δ n + B n) * (n:ℝ)^a ≤ 2 * K * L n := by linarith
  by_cases hs : 0 ≤ Δ n + B n
  · apply le_of_mul_le_mul_left (a := 4*K) _ hk
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hm),
      mul_nonneg (sub_nonneg.mpr hhalf) hk.le]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (show 0 ≤ Real.log n by linarith)]
