-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.reduction_to_partial_match
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:54:49.649221+00:00
-- url     : https://prove2.me/submissions/ed5e13e2-a0af-40e0-a88f-573e5ceda246

import Theorems.hex_10.hex_7e.Thm_SubsetSumPartialMatch_SubsetSum_reduction_core

open SubsetSumPartialMatch.SubsetSum

/-- Admissible exponent pairs are closed upward. -/
theorem admissible_mono {l r l' r' : ℝ} (h : AdmissiblePair l r) (hl : l ≤ l') (hr : r ≤ r') :
    AdmissiblePair l' r' := by
  obtain ⟨hl0, hr0, h⟩ := h
  refine ⟨hl0.trans hl, hr0.trans hr, fun ε hε => ?_⟩
  obtain ⟨P, hP, C, N, hC, hb⟩ := h ε hε
  refine ⟨P, hP, C, N, hC, fun n hn A B hA hB hy => ?_⟩
  obtain ⟨h1, h2⟩ := hb n hn A B hA hB hy
  refine ⟨h1, fun hN => ?_⟩
  obtain ⟨t, ht, hc⟩ := h2 hN
  refine ⟨t, ht, hc.trans ?_⟩
  have e1 : (2 : ℝ) ^ ((l + ε) * n) ≤ (2 : ℝ) ^ ((l' + ε) * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  have e2 : (2 : ℝ) ^ ((r + ε) * n) ≤ (2 : ℝ) ^ ((r' + ε) * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  have hA0 : (0 : ℝ) ≤ A.length := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B.length := Nat.cast_nonneg _
  apply mul_le_mul_of_nonneg_left _ hC.le
  have := mul_le_mul_of_nonneg_right e1 hA0
  have := mul_le_mul_of_nonneg_right e2 hB0
  linarith

/-- Running-time bounds are monotone in the exponent. -/
theorem solves_mono' {e e' : ℝ} (h : SolvesSubsetSumIn e) (hee : e ≤ e') :
    SolvesSubsetSumIn e' := by
  obtain ⟨P, h1, h2, h3⟩ := h
  refine ⟨P, h1, h2, fun B hB => ?_⟩
  obtain ⟨C, N, hC, hb⟩ := h3 B hB
  refine ⟨C, N, hC, fun n hn z τ hL ω => ?_⟩
  obtain ⟨t, ht, hc⟩ := hb n hn z τ hL ω
  exact ⟨t, ht, hc.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by norm_num) (mul_le_mul_of_nonneg_right hee (Nat.cast_nonneg n))) hC.le)⟩

theorem solution {l r ξ : ℝ} (hadm : AdmissiblePair l r) (hξ : 0 < ξ)
    (hlr : l + r ≤ 1 / 2 - 2 * ξ) {ε : ℝ} (hε : 0 < ε) :
    SolvesSubsetSumIn (1 / 2 - ξ / 9 + ε) := by
  set δ : ℝ := min ξ ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδξ : δ ≤ ξ / 4 := by rw [hδ]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδε : δ ≤ ε / 4 := by rw [hδ]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨l', hl1, hl2⟩ := exists_rat_btwn (show l < l + δ by linarith)
  obtain ⟨r', hr1, hr2⟩ := exists_rat_btwn (show r < r + δ by linarith)
  obtain ⟨ξ', hx1, hx2⟩ := exists_rat_btwn (show ξ - 2 * δ < ξ - δ by linarith)
  obtain ⟨ε', he1, he2⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
  have hadm' : AdmissiblePair (l' : ℝ) (r' : ℝ) := admissible_mono hadm hl1.le hr1.le
  have hξ' : (0 : ℝ) < ξ' := by linarith
  have hlr' : ((l' + r' : ℚ) : ℝ) ≤ ((1 / 2 - 2 * ξ' : ℚ) : ℝ) := by push_cast; linarith
  have hcore := reduction_core l' r' ξ' ε' hadm' (by exact_mod_cast hξ') (by exact_mod_cast hlr')
    (by exact_mod_cast he1)
  exact solves_mono' hcore (by linarith)
