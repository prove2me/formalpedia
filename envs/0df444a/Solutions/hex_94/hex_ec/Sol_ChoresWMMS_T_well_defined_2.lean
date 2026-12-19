-- Prove2me | solution 2 for ChoresWMMS.T_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T17:00:31.196671+00:00
-- url     : https://prove2.me/submissions/03b33a38-9cf6-44ec-a5f3-556bc955439f

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

set_option autoImplicit false

namespace ChoresWMMS
open Finset

/-- `Δ^{i-1} = 2^k^{i-1}` is even once `k ≥ 1` and `i ≥ 2`. -/
lemma pow_two_dvd (k i : ℕ) (hk : 1 ≤ k) (hi : 2 ≤ i) : 2 ∣ (2 ^ k) ^ (i - 1) :=
  dvd_trans (dvd_pow_self 2 (by omega)) (dvd_pow_self (2 ^ k) (by omega))

/-- For `i ≥ 2` the block size is exactly `3·(Δ^{i-1}/2)`: the division is not truncated. -/
lemma blockSize_eq (k i d : ℕ) (hi : 2 ≤ i) (hd : (2 ^ k) ^ (i - 1) = 2 * d) :
    T4.blockSize k i = 3 * d := by
  rw [T4.blockSize, if_neg (by omega), hd]
  omega

/-- **The engine.** `9·(m_1 + ⋯ + m_{i-1}) ≤ Δ^{i-1}` for every `i ≥ 2`, when `k ≥ 4`.
The inductive step needs `29 ≤ 2·2^k`, which is exactly what `k ≥ 4` provides. -/
lemma nine_sum_le (k : ℕ) (hk : 4 ≤ k) :
    ∀ i, 2 ≤ i → 9 * ∑ j ∈ Ico 1 i, T4.blockSize k j ≤ (2 ^ k) ^ (i - 1) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
      -- `Ico 1 2 = {1}` and `m_1 = 1`, so the claim is `9 ≤ 2^k`
      have h16 : 16 ≤ 2 ^ k := by
        calc (16 : ℕ) = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      simpa [T4.blockSize] using by omega
  | succ i hi ih =>
      obtain ⟨d, hd⟩ := pow_two_dvd k i (by omega) hi
      have hdpos : 0 < d := by
        have : 0 < (2 ^ k) ^ (i - 1) := by positivity
        omega
      -- split off the top term `m_i`
      have hsplit : ∑ j ∈ Ico 1 (i + 1), T4.blockSize k j
          = (∑ j ∈ Ico 1 i, T4.blockSize k j) + T4.blockSize k i :=
        Finset.sum_Ico_succ_top (by omega) _
      have hblock : T4.blockSize k i = 3 * d := blockSize_eq k i d hi hd
      -- `Δ^i = 2^k · Δ^{i-1} = 2^k · 2d`
      have hnext : (2 ^ k) ^ (i + 1 - 1) = 2 ^ k * (2 * d) := by
        have : i + 1 - 1 = (i - 1) + 1 := by omega
        rw [this, pow_succ, hd]
        ring
      have h29 : 29 ≤ 2 * 2 ^ k := by
        have h16 : 16 ≤ 2 ^ k := by
          calc (16 : ℕ) = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        omega
      rw [hsplit, hblock, hnext]
      rw [hd] at ih
      -- `9·S + 27d ≤ 2d + 27d = 29d ≤ 2^k · 2d`
      nlinarith [ih, hdpos, h29]

/-- All four facts, from the single bound `9·S ≤ Δ^{i-1}`. -/
theorem T_well_defined_core (k : ℕ) (hk : 4 ≤ k) (i : ℕ) (hi2 : 2 ≤ i) :
    9 * ∑ j ∈ Ico 1 i, T4.blockSize k j ≤ T4.blockSize k i ∧
    ∑ j ∈ Ico 1 i, T4.blockSize k j ≤ (2 ^ k) ^ (i - 1) / 2 ∧
    T4.tSize k i + ∑ j ∈ Ico 1 i, T4.blockSize k j = (2 ^ k) ^ (i - 1) / 2 ∧
    0 < T4.tSize k i := by
  obtain ⟨d, hd⟩ := pow_two_dvd k i (by omega) hi2
  have hdpos : 0 < d := by
    have : 0 < (2 ^ k) ^ (i - 1) := by positivity
    omega
  have hkey := nine_sum_le k hk i hi2
  rw [hd] at hkey
  have hblock : T4.blockSize k i = 3 * d := blockSize_eq k i d hi2 hd
  have hhalf : (2 ^ k) ^ (i - 1) / 2 = d := by rw [hd]; omega
  have htsize : T4.tSize k i = d - ∑ j ∈ Ico 1 i, T4.blockSize k j := by
    rw [T4.tSize, hhalf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hblock]; omega
  · rw [hhalf]; omega
  · rw [htsize, hhalf]; omega
  · rw [htsize]; omega

end ChoresWMMS

open ChoresWMMS Finset

/-- Target shape of `ChoresWMMS.T_well_defined`. -/
theorem solution (k : ℕ) (hk : 4 ≤ k) (i : ℕ) (hi2 : 2 ≤ i) :
    9 * ∑ j ∈ Ico 1 i, T4.blockSize k j ≤ T4.blockSize k i ∧
    ∑ j ∈ Ico 1 i, T4.blockSize k j ≤ (2 ^ k) ^ (i - 1) / 2 ∧
    T4.tSize k i + ∑ j ∈ Ico 1 i, T4.blockSize k j = (2 ^ k) ^ (i - 1) / 2 ∧
    0 < T4.tSize k i :=
  T_well_defined_core k hk i hi2

