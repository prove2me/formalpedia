-- Prove2me | solution 1 for MixedPB.greedy_cc_coverage_factor_decreases_to_one_sub_inv_e
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:20:23.976795+00:00
-- url     : https://prove2.me/submissions/b03a6ae1-28cc-46b2-b7fb-3b7813447c11

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
open Filter Topology

theorem solution :
    (∀ k : ℕ, 1 ≤ k → 1 - Real.exp (-1) ≤ 1 - (1 - 1 / (k : ℝ)) ^ k) ∧
    (∀ k : ℕ, 1 ≤ k →
      1 - (1 - 1 / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) ≤ 1 - (1 - 1 / (k : ℝ)) ^ k) ∧
    Tendsto (fun k : ℕ => 1 - (1 - 1 / (k : ℝ)) ^ k) atTop (𝓝 (1 - Real.exp (-1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := Real.one_sub_div_pow_le_exp_neg (n := k) (t := 1) hk'
    linarith
  · intro k hk
    suffices h : (1 - 1 / (k : ℝ)) ^ k ≤ (1 - 1 / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) by linarith
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
    · norm_num
    have K2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    set K : ℝ := (k : ℝ) with hK
    have hcast : ((k + 1 : ℕ) : ℝ) = K + 1 := by push_cast; rfl
    rw [hcast]
    set a : ℝ := 1 - 1 / K
    set b : ℝ := 1 - 1 / (K + 1)
    set x : ℝ := 1 / (K ^ 2 - 1)
    have hK2 : 0 < K ^ 2 - 1 := by nlinarith
    have ha : 0 ≤ a := by
      simp only [a]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hb : 0 ≤ b := by
      simp only [b]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hx : 0 ≤ x := by simp only [x]; positivity
    have hbx : b = a * (1 + x) := by
      simp only [a, b, x]
      field_simp
      ring
    have hbern : 1 + (k : ℝ) * x ≤ (1 + x) ^ k := one_add_mul_le_pow (by linarith) k
    have hkey : 1 ≤ b * (1 + K * x) := by
      simp only [b, x]
      have hK1 : (0 : ℝ) < K + 1 := by linarith
      have e : (1 - 1 / (K + 1)) * (1 + K * (1 / (K ^ 2 - 1))) =
          K * (K ^ 2 + K - 1) / ((K + 1) * (K ^ 2 - 1)) := by
        field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith
    calc a ^ k = a ^ k * 1 := by ring
      _ ≤ a ^ k * (b * (1 + K * x)) := by
          apply mul_le_mul_of_nonneg_left hkey (pow_nonneg ha k)
      _ ≤ a ^ k * (b * (1 + x) ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha k)
          exact mul_le_mul_of_nonneg_left hbern hb
      _ = b ^ (k + 1) := by rw [pow_succ, hbx, mul_pow]; ring
  · have h := (Real.tendsto_one_add_div_pow_exp (-1)).const_sub 1
    refine h.congr (fun k => ?_)
    congr 2
    ring
