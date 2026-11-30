-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sample_hits_variance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:06:11.314246+00:00
-- url     : https://prove2.me/submissions/477aadf7-0dc0-4fa9-a9e6-cc49d5030434

import Theorems.hex_90.hex_f6.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_mean
import Theorems.hex_6a.hex_b2.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_factorial2

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m : ℕ)
    (hm : m ≤ U.card) (hN : 2 ≤ U.card) :
    (∑ R ∈ U.powersetCard m, ((R ∩ W).card : ℝ) ^ 2) / (U.card.choose m : ℝ) -
        ((∑ R ∈ U.powersetCard m, ((R ∩ W).card : ℝ)) / (U.card.choose m : ℝ)) ^ 2 =
      (m : ℝ) * W.card * ((U.card : ℝ) - W.card) * ((U.card : ℝ) - m) /
        ((U.card : ℝ) ^ 2 * ((U.card : ℝ) - 1)) := by
  have h1 := sample_hits_mean U W hW m
  have h2 := sample_hits_factorial2 U W hW m
  have hc : ∀ k : ℕ, (k : ℝ) * ((k - 1 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Nat.cast_sub hk, Nat.cast_one]
  set T : ℝ := (U.card.choose m : ℝ) with hT
  set N : ℝ := (U.card : ℝ) with hNdef
  set w : ℝ := (W.card : ℝ) with hw
  set S1 : ℝ := ∑ R ∈ U.powersetCard m, ((R ∩ W).card : ℝ) with hS1
  set S2 : ℝ := ∑ R ∈ U.powersetCard m, ((R ∩ W).card : ℝ) ^ 2 with hS2
  have hTpos : 0 < T := by
    rw [hT]; exact_mod_cast Nat.choose_pos hm
  have hN2 : (2 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hN
  have e1 : S1 * N = m * w * T := by
    have := congrArg (fun t : ℕ => (t : ℝ)) h1
    simp only [Nat.cast_mul, Nat.cast_sum] at this
    exact this
  have e2 : (S2 - S1) * (N * (N - 1)) = m * (m - 1) * (w * (w - 1)) * T := by
    have := congrArg (fun t : ℕ => (t : ℝ)) h2
    simp only [Nat.cast_mul, Nat.cast_sum] at this
    rw [Finset.sum_congr rfl (fun R _ => hc (R ∩ W).card), hc U.card, hc m, hc W.card] at this
    rw [hS2, hS1, ← Finset.sum_sub_distrib]
    convert this using 2
    refine Finset.sum_congr rfl (fun R _ => ?_); ring
  have hN0 : N ≠ 0 := by linarith
  have hN1 : N - 1 ≠ 0 := by linarith
  have eS1 : S1 = m * w * T / N := by field_simp; linarith
  have eS2 : S2 = S1 + m * (m - 1) * (w * (w - 1)) * T / (N * (N - 1)) := by
    field_simp; linarith
  rw [eS2, eS1]
  field_simp
  ring
