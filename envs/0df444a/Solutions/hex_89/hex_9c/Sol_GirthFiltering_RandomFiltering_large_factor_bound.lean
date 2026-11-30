-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.large_factor_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:09:56.886992+00:00
-- url     : https://prove2.me/submissions/1ad48fd8-a0f2-4013-80bc-443f56ca4b38

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal
open GirthFiltering.RandomFiltering

theorem solution (c : ℝ) (hc : 5 < c) :
    ∃ D : ℝ, 0 < D ∧ ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n → 1 ≤ q → q ≤ n ^ 2 →
      0 < Real.log (Real.log (n : ℝ)) ∧ 1 < highFactor n c ∧
      Real.rpow (sizeFactor n q) (1 / (highFactor n c - 1)) ≤
        D * Real.rpow (Real.log (n : ℝ)) (5 / c) := by
  refine ⟨Real.exp 1, Real.exp_pos 1, ⌈Real.exp 2304⌉₊, ?_⟩
  intro n q hn hq hqn
  have hnR : Real.exp 2304 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hnR
  set L := Real.log (n : ℝ) with hL
  have hL2304 : 2304 ≤ L := by
    rw [hL]; rw [← Real.log_exp 2304]; exact Real.log_le_log (Real.exp_pos _) hnR
  have hL0 : 0 < L := by linarith
  set ℓ := Real.log L with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith)
  -- ℓ ≤ 2 √L
  set s := Real.sqrt L with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hL0
  have hss : s * s = L := Real.mul_self_sqrt hL0.le
  have hs48 : 48 ≤ s := by
    rw [hs]; rw [show (48:ℝ) = Real.sqrt (48 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hℓs : ℓ ≤ 2 * s := by
    have h1 : Real.log s = ℓ / 2 := by rw [hs, Real.log_sqrt hL0.le]
    have h2 := Real.log_le_sub_one_of_pos hs0
    linarith
  have hℓL : ℓ < L := by
    have := Real.log_le_sub_one_of_pos hL0; linarith
  have hcL : 0 < c * L - ℓ := by nlinarith
  refine ⟨hℓ0, ?_, ?_⟩
  · unfold highFactor
    rw [← hL, ← hℓ, lt_div_iff₀ hℓ0]
    nlinarith
  -- size factor bounds
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqn' : (q : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hqn
  have hsF0 : 0 < sizeFactor n q := by unfold sizeFactor; positivity
  have hsF : sizeFactor n q ≤ 24 * (n : ℝ) ^ 5 := by
    unfold sizeFactor
    have h3 : 2 * (q : ℝ) + 1 ≤ 3 * (n : ℝ) ^ 2 := by linarith
    have h4 : 8 * (q : ℝ) * n ≤ 8 * (n : ℝ) ^ 2 * n := by
      have := mul_le_mul_of_nonneg_right hqn' hn0.le; nlinarith
    calc 8 * (q : ℝ) * n * (2 * q + 1) ≤ 8 * (n : ℝ) ^ 2 * n * (3 * (n : ℝ) ^ 2) :=
          mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = 24 * (n : ℝ) ^ 5 := by ring
  have hlogsF : Real.log (sizeFactor n q) ≤ Real.log 24 + 5 * L := by
    have := Real.log_le_log hsF0 hsF
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    rw [hL]; push_cast at this; linarith
  have hlogsF0 : 0 ≤ Real.log (sizeFactor n q) := by
    apply Real.log_nonneg
    unfold sizeFactor
    have : (1:ℝ) ≤ n := by
      have := Real.add_one_le_exp (2304:ℝ); linarith
    have h5 : (1:ℝ) ≤ (q:ℝ) * n := by nlinarith
    nlinarith
  have hlog24 : Real.log 24 ≤ 23 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 24 by norm_num); linarith
  -- exponent bound
  have hk : highFactor n c - 1 = (c * L - ℓ) / ℓ := by
    unfold highFactor; rw [← hL, ← hℓ]; field_simp
  have hexp : Real.log (sizeFactor n q) * (1 / (highFactor n c - 1)) ≤ 5 / c * ℓ + 1 := by
    rw [hk, one_div_div, ← mul_div_assoc, div_le_iff₀ hcL]
    have hc0 : 0 < c := by linarith
    have e1 : Real.log (sizeFactor n q) * ℓ ≤ (Real.log 24 + 5 * L) * ℓ :=
      mul_le_mul_of_nonneg_right hlogsF hℓ0.le
    have e2 : (Real.log 24 + 1) * ℓ ≤ L := by
      have : (Real.log 24 + 1) * ℓ ≤ 24 * (2 * s) := by
        have : Real.log 24 + 1 ≤ 24 := by linarith
        exact mul_le_mul this hℓs hℓ0.le (by norm_num)
      nlinarith
    have e3 : 5 / c * ℓ ^ 2 ≤ 4 * L := by
      have h1 : 5 / c ≤ 1 := by rw [div_le_one hc0]; linarith
      have h2 : ℓ ^ 2 ≤ 4 * L := by nlinarith
      have h3 : 0 ≤ ℓ ^ 2 := sq_nonneg _
      nlinarith
    have e4 : 5 * L ≤ c * L := by nlinarith
    have expand : (5 / c * ℓ + 1) * (c * L - ℓ) = 5 * ℓ * L - 5 / c * ℓ ^ 2 + c * L - ℓ := by
      field_simp; ring
    rw [expand]; nlinarith
  have hrp : Real.rpow (sizeFactor n q) (1 / (highFactor n c - 1)) =
      Real.exp (Real.log (sizeFactor n q) * (1 / (highFactor n c - 1))) := by
    show sizeFactor n q ^ (1 / (highFactor n c - 1)) = _
    rw [Real.rpow_def_of_pos hsF0]
  have hrL : Real.rpow L (5 / c) = Real.exp (ℓ * (5 / c)) := by
    show L ^ (5 / c) = _
    rw [Real.rpow_def_of_pos hL0]
  rw [hrp, hrL, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith
