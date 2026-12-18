-- Prove2me | solution 1 for ChoresWMMS.inequality_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:20:40.396299+00:00
-- url     : https://prove2.me/submissions/32f60f3a-9295-4cd9-a936-8a4b26bc9296

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ChoresWMMS
open Finset

namespace Ineq3

lemma blockSize_cast {k j : ℕ} (hk : 1 ≤ k) (hj : 2 ≤ j) :
    (T4.blockSize k j : ℝ) = 3 / 2 * ((2 : ℝ) ^ k) ^ (j - 1) := by
  unfold T4.blockSize
  rw [if_neg (by omega)]
  have hdvd : 2 ∣ 3 * (2 ^ k) ^ (j - 1) :=
    Dvd.dvd.mul_left (dvd_pow (dvd_pow_self 2 (by omega)) (by omega)) 3
  rw [Nat.cast_div hdvd (by norm_num)]
  push_cast
  ring

lemma sum_bound {k : ℕ} (hk : 1 ≤ k) (hD : (1 : ℝ) < 2 ^ k) (n : ℕ) :
    (∑ j ∈ Ico 1 (n + 2), (T4.blockSize k j : ℝ)) ≤
      3 / 2 * ((2 : ℝ) ^ k) ^ (n + 1) / ((2 : ℝ) ^ k - 1) := by
  set D : ℝ := (2 : ℝ) ^ k with hDdef
  have hD1 : 0 < D - 1 := by linarith
  induction n with
  | zero =>
    simp only [zero_add, Nat.reduceAdd]
    rw [show Ico 1 2 = {1} by rfl, Finset.sum_singleton]
    simp only [T4.blockSize, if_true, Nat.cast_one, pow_one]
    rw [le_div_iff₀ hD1]
    nlinarith
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), blockSize_cast hk (by omega)]
    have h : 3 / 2 * D ^ (n + 1) / (D - 1) + 3 / 2 * D ^ (n + 2 - 1) =
        3 / 2 * D ^ (n + 1 + 1) / (D - 1) := by
      rw [show n + 2 - 1 = n + 1 by omega]
      field_simp
      ring
    rw [← h]
    linarith

end Ineq3

end ChoresWMMS

open ChoresWMMS ChoresWMMS.Ineq3 Finset in
theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (i : ℕ) (hi2 : 2 ≤ i) (hik : i ≤ k - 1) :
    (∑ j ∈ Finset.Ico 1 i, (T4.blockSize k j : ℝ)) ≤
        3 / 2 * ((2 : ℝ) ^ k) ^ (i - 1) / ((2 : ℝ) ^ k - 1) ∧
      3 / 2 * ((2 : ℝ) ^ k) ^ (i - 1) / ((2 : ℝ) ^ k - 1) < 2 * ((2 : ℝ) ^ k) ^ (i - 2) ∧
      2 * ((2 : ℝ) ^ k) ^ (i - 2) ≤ ((2 : ℝ) ^ k) ^ (i - 1) / 6 ∧
      ((2 : ℝ) ^ k) ^ (i - 1) / 6 = (T4.blockSize k i : ℝ) / 9 ∧
      9 * ∑ j ∈ Finset.Ico 1 i, T4.blockSize k j ≤ T4.blockSize k i := by
  have he2 : ε ^ 2 < 1 := by nlinarith
  have h4 : (4 : ℝ) < 4 / ε ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hk5 : 5 ≤ k := by
    have : (4 : ℝ) < k := lt_trans h4 hk
    exact_mod_cast this
  have hk1 : 1 ≤ k := by omega
  set D : ℝ := (2 : ℝ) ^ k with hDdef
  have hD32 : (32 : ℝ) ≤ D := by
    rw [hDdef]
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk5
  have hD1 : 0 < D - 1 := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
  have hDn : 0 < D ^ n := by positivity
  have c1 := sum_bound hk1 (by linarith) n
  have c2 : 3 / 2 * D ^ (n + 1) / (D - 1) < 2 * D ^ n := by
    rw [div_lt_iff₀ hD1, pow_succ]
    nlinarith
  have c3 : 2 * D ^ n ≤ D ^ (n + 1) / 6 := by
    rw [le_div_iff₀ (by norm_num), pow_succ]
    nlinarith
  have c4 : D ^ (n + 1) / 6 = (T4.blockSize k (n + 2) : ℝ) / 9 := by
    rw [blockSize_cast hk1 (by omega), show n + 2 - 1 = n + 1 by omega]
    ring
  refine ⟨c1, c2, c3, c4, ?_⟩
  have hreal : (9 * ∑ j ∈ Finset.Ico 1 (n + 2), T4.blockSize k j : ℕ) ≤
      (T4.blockSize k (n + 2) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal
