-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.halving_stages_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:51:17.884503+00:00
-- url     : https://prove2.me/submissions/0b92ce27-8a80-43c8-8938-2d4efd742b03

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (d₀ : ℕ) (hd : 1 ≤ d₀) :
    -- the halving schedule d ↦ ⌊d/2⌋ started at d₀ gives d₀ / 2^i at stage i
    (∀ i : ℕ, (fun d : ℕ => d / 2)^[i] d₀ = d₀ / 2 ^ i) ∧
    -- every stage up to ⌊log₂ d₀⌋ has d ≥ 1, and that stage has d = 1
    (∀ i ≤ Nat.log 2 d₀, 1 ≤ d₀ / 2 ^ i) ∧ d₀ / 2 ^ Nat.log 2 d₀ = 1 ∧
    -- the stage sizes sum to at most 2 d₀
    (∀ k : ℕ, ((Finset.range k).sum fun i => (d₀ / 2 ^ i : ℕ)) ≤ 2 * d₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, Nat.div_div_eq_div_mul, pow_succ]
  · intro i hi
    rw [Nat.one_le_div_iff (by positivity)]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hi) (Nat.pow_log_le_self 2 (by omega))
  · apply le_antisymm
    · have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) d₀
      rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
      rw [pow_succ] at h1
      omega
    · rw [Nat.one_le_div_iff (by positivity)]
      exact Nat.pow_log_le_self 2 (by omega)
  · intro k
    have hR : ((Finset.range k).sum fun i => ((d₀ / 2 ^ i : ℕ) : ℝ)) ≤ 2 * d₀ := by
      calc ((Finset.range k).sum fun i => ((d₀ / 2 ^ i : ℕ) : ℝ))
          ≤ (Finset.range k).sum fun i => (d₀ : ℝ) * (1 / 2) ^ i := by
            apply Finset.sum_le_sum
            intro i _
            calc ((d₀ / 2 ^ i : ℕ) : ℝ) ≤ (d₀ : ℝ) / ((2 ^ i : ℕ) : ℝ) := Nat.cast_div_le
              _ = (d₀ : ℝ) * (1 / 2) ^ i := by push_cast; rw [one_div_pow]; ring
        _ = (d₀ : ℝ) * (Finset.range k).sum fun i => (1 / 2 : ℝ) ^ i := by
            rw [Finset.mul_sum]
        _ ≤ (d₀ : ℝ) * 2 := by
            apply mul_le_mul_of_nonneg_left (sum_geometric_two_le k) (by positivity)
        _ = 2 * d₀ := by ring
    exact_mod_cast hR
