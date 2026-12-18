-- Prove2me | solution 1 for AutobidInapprox.rev_param_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:25:22.566192+00:00
-- url     : https://prove2.me/submissions/a6463c18-bf89-4326-a468-992e6946c0f3

import Mathlib

theorem solution (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (d s nC T nS : ℕ) (hd : 1 ≤ d)
    (hs : 1 ≤ s) (hT : 1 ≤ T) (M lam K η : ℝ) (hM : M = 2 / δ) (hlam : lam = 2 * d / δ)
    (hK : K = lam * M * (s - 1) / ε) (hη : η = δ * nC / (d * (s * M + K)))
    (hnS : (T : ℝ) * (1 - 2 * d / lam) ≤ nS) :
    η * (d * (s * M + K)) + (1 - (nS : ℝ) / T) * nC + 2 * nC / M ≤ 3 * δ * nC := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hC0 : (0 : ℝ) ≤ nC := Nat.cast_nonneg _
  have hM0 : 0 < M := by rw [hM]; positivity
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hK0 : 0 ≤ K := by
    rw [hK]; apply div_nonneg _ hε.le
    exact mul_nonneg (mul_nonneg hlam0.le hM0.le) (by linarith)
  have hden : 0 < (d : ℝ) * (s * M + K) := by
    have : 0 < (s : ℝ) * M := by positivity
    positivity
  -- first term: δ|C|
  have e1 : η * (d * (s * M + K)) = δ * nC := by
    rw [hη, div_mul_cancel₀ _ hden.ne']
  -- second term: at most 2d|C|/λ = δ|C|
  have h2 : 1 - (nS : ℝ) / T ≤ 2 * d / lam := by
    have : (nS : ℝ) / T ≥ 1 - 2 * d / lam := by rw [ge_iff_le, le_div_iff₀ hT']; linarith
    linarith
  have e2 : 2 * (d : ℝ) / lam = δ := by rw [hlam]; field_simp
  -- third term: 2|C|/M = δ|C|
  have e3 : 2 * (nC : ℝ) / M = δ * nC := by rw [hM]; field_simp
  rw [e1, e3]
  have : (1 - (nS : ℝ) / T) * nC ≤ δ * nC := by
    rw [e2] at h2; exact mul_le_mul_of_nonneg_right h2 hC0
  linarith
