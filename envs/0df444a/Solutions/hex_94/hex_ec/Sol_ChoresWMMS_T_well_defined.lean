-- Prove2me | solution 1 for ChoresWMMS.T_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:56:04.938957+00:00
-- url     : https://prove2.me/submissions/84243245-2946-4ce5-ae76-642b1eb7267e

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS
namespace TWD

open Finset T4

theorem even_P (k i : ℕ) (hk : 1 ≤ k) (hi : 2 ≤ i) :
    (2 ^ k) ^ (i - 1) = 2 * ((2 ^ k) ^ (i - 1) / 2) := by
  have : 2 ∣ (2 ^ k) ^ (i - 1) := dvd_pow (dvd_pow_self 2 (by omega)) (by omega)
  omega

theorem block_eq (k i : ℕ) (hk : 1 ≤ k) (hi : 2 ≤ i) :
    blockSize k i = 3 * ((2 ^ k) ^ (i - 1) / 2) := by
  have h := even_P k i hk hi
  simp only [blockSize, show i ≠ 1 by omega, if_false]
  omega

theorem Q_succ (k i : ℕ) (hk : 1 ≤ k) (hi : 2 ≤ i) :
    (2 ^ k) ^ (i + 1 - 1) / 2 = 2 ^ k * ((2 ^ k) ^ (i - 1) / 2) := by
  have h := even_P k i hk hi
  rw [show i + 1 - 1 = (i - 1) + 1 by omega, pow_succ]
  set Q := (2 ^ k) ^ (i - 1) / 2
  rw [h, show 2 * Q * 2 ^ k = 2 * (2 ^ k * Q) by ring]
  exact Nat.mul_div_cancel_left _ (by norm_num)

theorem key (k : ℕ) (hk : 4 ≤ k) :
    ∀ i, 2 ≤ i → 3 * ∑ j ∈ Ico 1 i, blockSize k j ≤ (2 ^ k) ^ (i - 1) / 2 := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    simp only [show Ico 1 2 = {1} by rfl, sum_singleton, blockSize, if_true]
    have : 16 ≤ 2 ^ k := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    simp only [show 2 - 1 = 1 by rfl, pow_one]
    omega
  | succ i hi ih =>
    rw [sum_Ico_succ_top (by omega), Q_succ k i (by omega) hi, block_eq k i (by omega) hi]
    have hD : 16 ≤ 2 ^ k := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    set Q := (2 ^ k) ^ (i - 1) / 2
    set S := ∑ j ∈ Ico 1 i, blockSize k j
    have : 16 * Q ≤ 2 ^ k * Q := Nat.mul_le_mul_right Q hD
    omega

end TWD
end ChoresWMMS

open ChoresWMMS ChoresWMMS.TWD Finset in
theorem solution (k : ℕ) (hk : 4 ≤ k) (i : ℕ) (hi2 : 2 ≤ i) :
    9 * ∑ j ∈ Ico 1 i, T4.blockSize k j ≤ T4.blockSize k i ∧
    ∑ j ∈ Ico 1 i, T4.blockSize k j ≤ (2 ^ k) ^ (i - 1) / 2 ∧
    T4.tSize k i + ∑ j ∈ Ico 1 i, T4.blockSize k j = (2 ^ k) ^ (i - 1) / 2 ∧
    0 < T4.tSize k i := by
  have h := key k hk i hi2
  have hb := block_eq k i (by omega) hi2
  have hQ : 1 ≤ (2 ^ k) ^ (i - 1) / 2 := by
    have h1 : 1 ≤ ∑ j ∈ Ico 1 i, T4.blockSize k j := by
      have : (1 : ℕ) ∈ Ico 1 i := by simp; omega
      calc 1 = T4.blockSize k 1 := by simp [T4.blockSize]
        _ ≤ _ := single_le_sum (fun j _ => Nat.zero_le _) this
    omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · simp only [T4.tSize]; omega
  · simp only [T4.tSize]; omega
