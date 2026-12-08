-- Prove2me | solution 1 for AdiabaticQPE.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T09:26:10.697038+00:00
-- url     : https://prove2.me/submissions/b46576bf-da53-4d89-afad-6c5b971572f5

import Mathlib

open Real Filter

/-! Solution to `AdiabaticQPE.lemma_5` (arXiv:2605.22770v1, Lemma 5). Pick `K ≥ 2 + q` with
`exp K / K^q ≥ (1 + 1/c) e^{1+q}` (`tendsto_exp_div_rpow_atTop`) and set `C_q = K^q / c`. With
`ℓ = log(e + L) ≥ 1`: `L ≤ e^ℓ`, `ℓ^q ≤ e^{qℓ}`, so `e + A ≤ (1 + C_q) e^{(1+q)ℓ} ≤ e^{Kℓ}`, hence
`log(e + A)^q ≤ K^q ℓ^q` and `c A / log(e + A)^q ≥ L`. No reused code. -/

theorem solution (q c : ℝ) (hq : 1 < q) (hc : 0 < c) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ L : ℝ, 1 ≤ L →
      Real.exp (-(c * (Cq * L * Real.log (Real.exp 1 + L) ^ q) /
          Real.log (Real.exp 1 + Cq * L * Real.log (Real.exp 1 + L) ^ q) ^ q)) ≤
        Real.exp (-L) := by
  -- choose K ≥ 2 + q with exp K / K^q ≥ (1 + 1/c) exp(1+q)
  obtain ⟨K, hK, hK2⟩ := ((tendsto_exp_div_rpow_atTop q).eventually_ge_atTop
      ((1 + 1 / c) * exp (1 + q))).and (eventually_ge_atTop (2 + q)) |>.exists
  have hK0 : 0 < K := by linarith
  have hKq1 : 1 ≤ K ^ q := Real.one_le_rpow (by linarith) (by linarith)
  refine ⟨K ^ q / c, by positivity, fun L hL => ?_⟩
  set ℓ := log (exp 1 + L) with hℓ
  have hpos : 0 < exp 1 + L := by positivity
  have hℓ1 : 1 ≤ ℓ := by
    have := Real.log_le_log (exp_pos 1) (by linarith : exp 1 ≤ exp 1 + L)
    rwa [Real.log_exp] at this
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hLe : L ≤ exp ℓ := by rw [hℓ, Real.exp_log hpos]; linarith [exp_pos 1]
  have hℓq : ℓ ^ q ≤ exp (ℓ * q) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow hℓ0 (by linarith [Real.add_one_le_exp ℓ]) (by linarith)
  set A := K ^ q / c * L * ℓ ^ q with hA
  have hA0 : 0 ≤ A := by positivity
  -- e + A ≤ exp (K ℓ)
  have hexpA : exp 1 + A ≤ exp (K * ℓ) := by
    have h1 : A ≤ K ^ q / c * exp ((1 + q) * ℓ) := by
      have : (1 + q) * ℓ = ℓ + ℓ * q := by ring
      rw [this, Real.exp_add, hA, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hLe hℓq (by positivity) (exp_pos _).le)
        (by positivity)
    have h2 : exp 1 ≤ exp ((1 + q) * ℓ) := Real.exp_le_exp.2 (by nlinarith)
    have h3 : 1 + K ^ q / c ≤ exp (K - (1 + q)) := by
      rw [Real.exp_sub]
      rw [le_div_iff₀ (exp_pos _)]
      have := (le_div_iff₀ (by positivity : 0 < K ^ q)).1 hK
      have h4 : (1 + K ^ q / c) ≤ (1 + 1 / c) * K ^ q := by
        rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]; linarith
      calc (1 + K ^ q / c) * exp (1 + q) ≤ (1 + 1 / c) * K ^ q * exp (1 + q) :=
            mul_le_mul_of_nonneg_right h4 (exp_pos _).le
        _ = (1 + 1 / c) * exp (1 + q) * K ^ q := by ring
        _ ≤ exp K := this
    have h5 : exp (K - (1 + q)) ≤ exp ((K - (1 + q)) * ℓ) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc exp 1 + A ≤ exp ((1 + q) * ℓ) + K ^ q / c * exp ((1 + q) * ℓ) := add_le_add h2 h1
      _ = (1 + K ^ q / c) * exp ((1 + q) * ℓ) := by ring
      _ ≤ exp ((K - (1 + q)) * ℓ) * exp ((1 + q) * ℓ) :=
          mul_le_mul_of_nonneg_right (h3.trans h5) (exp_pos _).le
      _ = exp (K * ℓ) := by rw [← Real.exp_add]; ring_nf
  have hlogA : log (exp 1 + A) ≤ K * ℓ := by
    have := Real.log_le_log (by positivity) hexpA
    rwa [Real.log_exp] at this
  have hlogA0 : 0 < log (exp 1 + A) := by
    apply Real.log_pos; linarith [Real.add_one_le_exp 1]
  have hD : log (exp 1 + A) ^ q ≤ K ^ q * ℓ ^ q := by
    rw [← Real.mul_rpow hK0.le hℓ0]
    exact Real.rpow_le_rpow hlogA0.le hlogA (by linarith)
  apply Real.exp_le_exp.2
  rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
  calc L * log (exp 1 + A) ^ q ≤ L * (K ^ q * ℓ ^ q) := mul_le_mul_of_nonneg_left hD (by linarith)
    _ = c * A := by rw [hA]; field_simp
