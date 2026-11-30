-- Prove2me | solution 1 for FactorialHypergraph.abs_T_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:56:02.189219+00:00
-- url     : https://prove2.me/submissions/de058652-5bb2-46d9-b2cc-6101d8e6a9a4

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Theorems.hex_eb.hex_3e.Thm_FactorialHypergraph_abs_sum_chi5_Ioc_le
import Theorems.hex_6f.hex_9d.Thm_FactorialHypergraph_abs_sum_mul_le_of_antitone


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) : |T N| ≤ 2 := by
  have hIcc : ∀ k : ℕ, Finset.Icc 1 k = Finset.Ioc 0 k := fun _ => rfl
  have hanti : ∀ n : ℕ, 2 < n → Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ≤ Real.log n / n := by
    intro n hn
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have he : Real.exp 1 ≤ (n : ℝ) :=
      le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h3
    exact Real.log_div_self_antitoneOn (Set.mem_setOf.mpr he)
      (Set.mem_setOf.mpr (by linarith)) (by linarith)
  have hlog3 : Real.log 3 ≤ 1.4 := by
    have h1 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    nlinarith [Real.log_two_lt_d9]
  rcases le_or_gt N 2 with hN | hN
  · interval_cases N <;> simp [T, chi5, Finset.sum_Icc_succ_top] ;
      rw [abs_le] ; constructor <;> nlinarith [Real.log_two_lt_d9, Real.log_two_gt_d9]
  · have hsplit : T N = (∑ n ∈ Finset.Icc 1 2, chi5 n * Real.log n / n)
        + ∑ n ∈ Finset.Ioc 2 N, chi5 n * (Real.log n / n) := by
      rw [T, hIcc N, hIcc 2, ← Finset.sum_Ioc_consecutive (fun n => chi5 n * Real.log n / n)
        (Nat.zero_le 2) (le_of_lt hN)]
      simp only [mul_div_assoc]
    have h1 : |∑ n ∈ Finset.Icc 1 2, chi5 n * Real.log n / n| ≤ 1 := by
      norm_num [chi5, Finset.sum_Icc_succ_top, abs_le]
      constructor <;> nlinarith [Real.log_two_lt_d9, Real.log_two_gt_d9]
    have h2 : |∑ n ∈ Finset.Ioc 2 N, chi5 n * (Real.log n / n)| ≤ 2 * (Real.log 3 / 3) := by
      have h := abs_sum_mul_le_of_antitone (c := chi5) (f := fun n : ℕ => Real.log n / n)
        (B := 2) (M := 2) (N := N) (fun m => abs_sum_chi5_Ioc_le 2 m)
        (fun n _ => by positivity)
        (fun n hn => by push_cast; exact hanti n hn)
      simpa using h
    have hfin : |T N| ≤ 1 + 2 * (Real.log 3 / 3) := by
      rw [hsplit]; exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    linarith
end FactorialHypergraph
