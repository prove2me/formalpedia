-- Prove2me | solution 1 for FactorialHypergraph.sum_log_div_mul_pred_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:59:43.348336+00:00
-- url     : https://prove2.me/submissions/9bdbcde0-00f2-4e94-8d8e-a0f8c51d1466

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Theorems.hex_e4.hex_f2.Thm_FactorialHypergraph_log_le_two_sqrt


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ∑ p ∈ primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ C := by
  classical
  set g : ℕ → ℝ := fun n => Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) with hg
  have hg0 : ∀ n, 0 ≤ g n := by
    intro n
    match n with
    | 0 => simp [hg]
    | 1 => simp [hg]
    | (k + 2) =>
      have h1 : (0 : ℝ) ≤ Real.log (k + 2) := Real.log_nonneg (by linarith)
      simp only [hg]
      push_cast
      have h2 : (0 : ℝ) ≤ ((k : ℝ) + 2) * (((k : ℝ) + 2) - 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      positivity
  have key : ∀ n : ℕ, 4 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) = 4 / ((n : ℝ) * Real.sqrt n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one,
        Real.sqrt_eq_rpow]
      ring
  have hsum : Summable g := by
    have h4 : Summable (fun n : ℕ => 4 / ((n : ℝ) * Real.sqrt n)) := by
      have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [Real.summable_one_div_nat_rpow]; norm_num
      exact (h.mul_left 4).congr key
    refine Summable.of_nonneg_of_le hg0 ?_ h4
    intro n
    match n with
    | 0 => simp [hg]
    | 1 => norm_num [hg]
    | (k + 2) =>
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hlog : Real.log ((k : ℝ) + 2) ≤ 2 * Real.sqrt ((k : ℝ) + 2) := log_le_two_sqrt hpos
      have hsq : Real.sqrt ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) = (k : ℝ) + 2 :=
        Real.mul_self_sqrt (by linarith)
      simp only [hg]
      push_cast
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      have h1 : Real.log ((k : ℝ) + 2) * (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2))
          ≤ (2 * Real.sqrt ((k : ℝ) + 2)) * (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
      have h2 : (2 * Real.sqrt ((k : ℝ) + 2)) * (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2))
          = 2 * ((k : ℝ) + 2) * ((k : ℝ) + 2) := by nlinarith [hsq]
      nlinarith [h1, h2]
  refine ⟨∑' n, g n, tsum_nonneg hg0, fun N => ?_⟩
  calc ∑ p ∈ primesLE N, g p ≤ ∑ n ∈ Finset.range (N + 1), g n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => hg0 n)
    _ ≤ ∑' n, g n := hsum.sum_le_tsum _ (fun n _ => hg0 n)
end FactorialHypergraph
