-- Prove2me | solution 1 for CollectiveTreeExploration.Async.Optimality.lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:27:57.955949+00:00
-- url     : https://prove2.me/submissions/40c51386-5fd9-4e5a-a818-3d69e82de06d

import Mathlib
import Definitions.hex_6a.hex_9d.Def_CollectiveTreeExploration_Async_Exploration
import Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal
import Theorems.hex_21.hex_55.Thm_CollectiveTreeExploration_Async_Optimality_acte_to_traversal
import Theorems.hex_6f.hex_be.Thm_CollectiveTreeExploration_Async_Optimality_overhead_to_competitive
import Theorems.hex_0d.hex_6e.Thm_CollectiveTreeExploration_Async_Optimality_traversal_lower_bound

open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async
namespace CollectiveTreeExploration.Async.Optimality.LBGlue
lemma sixteen_mul_lt (w : ℕ) (hw : 6 ≤ w) : 16 * w * 2 ^ (2 * w) < 2 ^ (4 * w) := by
  have h1 : 16 * w < 2 ^ (2 * w) := by
    induction w, hw using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring
      rw [this]; omega
  have h2 : 0 < 2 ^ (2 * w) := by positivity
  calc 16 * w * 2 ^ (2 * w) < 2 ^ (2 * w) * 2 ^ (2 * w) := Nat.mul_lt_mul_of_pos_right h1 h2
    _ = 2 ^ (4 * w) := by rw [← pow_add]; ring_nf
end CollectiveTreeExploration.Async.Optimality.LBGlue
open CollectiveTreeExploration.Async.Optimality in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ A : ExplorationAlgorithm k, LegalExploration A →
      ENNReal.ofReal (c * Real.log k ^ 2) ≤ normalizedRegret A := by
  obtain ⟨c₀, hc₀, w₀, hLB⟩ := traversal_lower_bound
  set W : ℕ := ⌈22 / c₀⌉₊ + 1 with hWdef
  set N₀ : ℕ := max w₀ (max 6 W) with hN₀
  refine ⟨c₀ / 6144, by positivity, 2 ^ (4 * N₀), ?_⟩
  intro k hk A hA
  have hk1 : 1 ≤ k := le_trans Nat.one_le_two_pow hk
  have hk0 : k ≠ 0 := by omega
  set m := Nat.log 2 k with hm
  have hm1 : 2 ^ m ≤ k := Nat.pow_log_le_self 2 hk0
  have hm2 : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hNm : 4 * N₀ ≤ m := by
    rw [hm]; exact Nat.le_log_of_pow_le (by norm_num) hk
  set w := m / 4 with hw
  have hwN : N₀ ≤ w := by omega
  have hw6 : 6 ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hwN
  have hwW : W ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hwN
  have hw0 : w₀ ≤ w := le_trans (le_max_left _ _) hwN
  have h2w : 2 ^ (4 * w) ≤ k := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hm1
  have hcond : 16 * w * 2 ^ (2 * w) < k := lt_of_lt_of_le (LBGlue.sixteen_mul_lt w hw6) h2w
  unfold normalizedRegret
  apply le_sInf
  intro r hr
  by_cases hrt : r = ⊤
  · rw [hrt]; exact le_top
  set r' := r.toReal with hr'
  have hrr : ENNReal.ofReal r' = r := ENNReal.ofReal_toReal hrt
  have hr'0 : 0 ≤ r' := ENNReal.toReal_nonneg
  obtain ⟨x, hx, hover⟩ := acte_to_traversal k hk1 A hA r' hr'0 (by rw [hrr]; exact hr)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have ha : (4 / (k : ℝ)) < 1 / ((w : ℝ) * 2 ^ (2 * w + 2)) := by
    have hcR : (16 * w * 2 ^ (2 * w) : ℝ) < k := by exact_mod_cast hcond
    have hpos : (0 : ℝ) < (w : ℝ) * 2 ^ (2 * w + 2) := by
      have : (1 : ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
      positivity
    rw [div_lt_div_iff₀ hkR hpos]
    have : (w : ℝ) * 2 ^ (2 * w + 2) = 4 * (w * 2 ^ (2 * w)) := by ring
    nlinarith
  obtain ⟨z, hzF, hzC⟩ := overhead_to_competitive w (by omega) (4 / (k : ℝ)) (3 * r')
    (by positivity) ha x hx hover
  have hC := hLB w hw0 z hzF _ hzC
  rw [← hrr]
  apply ENNReal.ofReal_le_ofReal
  have hwR : (W : ℝ) ≤ w := by exact_mod_cast hwW
  have hW : 22 / c₀ ≤ (W : ℝ) - 1 := by
    rw [hWdef]; push_cast; linarith [Nat.le_ceil (22 / c₀)]
  have hwge1 : (1 : ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
  have hcw : 22 ≤ c₀ * (w : ℝ) ^ 2 := by
    have h1 : 22 / c₀ ≤ (w : ℝ) := by linarith
    have h2 : 22 ≤ c₀ * w := by rwa [div_le_iff₀ hc₀, mul_comm] at h1
    nlinarith
  have hlog0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk1)
  have hlogk : Real.log k ≤ 8 * w := by
    have h1 : Real.log k < Real.log ((2 : ℝ) ^ (m + 1)) := by
      apply Real.log_lt_log hkR; exact_mod_cast hm2
    rw [Real.log_pow] at h1
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmw : ((m : ℝ) + 1) ≤ 8 * w := by
      have : m + 1 ≤ 8 * w := by omega
      exact_mod_cast this
    push_cast at h1
    nlinarith
  have hsq : Real.log k ^ 2 ≤ 64 * (w : ℝ) ^ 2 := by nlinarith
  nlinarith
