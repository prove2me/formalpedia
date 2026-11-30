-- Prove2me | solution 1 for FactorialHypergraph.abs_sum_mul_le_of_antitone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:04:41.709569+00:00
-- url     : https://prove2.me/submissions/0646ac60-1100-4e43-9e9f-e8289df5a167

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Theorems.hex_50.hex_24.Thm_FactorialHypergraph_sum_Ico_sub_succ
import Theorems.hex_69.hex_94.Thm_FactorialHypergraph_sum_Ioc_by_parts

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {c f : ℕ → ℝ} {B : ℝ} {M N : ℕ}
    (hpart : ∀ m, |∑ n ∈ Finset.Ioc M m, c n| ≤ B)
    (hf0 : ∀ n, M < n → 0 ≤ f n) (hanti : ∀ n, M < n → f (n + 1) ≤ f n) :
    |∑ n ∈ Finset.Ioc M N, c n * f n| ≤ B * f (M + 1) := by
  have hB : 0 ≤ B := by have := hpart M; simpa using this
  rcases le_or_gt N M with hNM | hNM
  · rw [Finset.Ioc_eq_empty (by omega)]
    simpa using mul_nonneg hB (hf0 (M + 1) (by omega))
  · have hMN : M ≤ N := le_of_lt hNM
    rw [sum_Ioc_by_parts c f M hMN]
    have h1 : |(∑ n ∈ Finset.Ioc M N, c n) * f N| ≤ B * f N := by
      rw [abs_mul, abs_of_nonneg (hf0 N hNM)]
      exact mul_le_mul_of_nonneg_right (hpart N) (hf0 N hNM)
    have h2 : |∑ n ∈ Finset.Ico (M + 1) N, (∑ k ∈ Finset.Ioc M n, c k) * (f n - f (n + 1))|
        ≤ B * (f (M + 1) - f N) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hb : ∀ n ∈ Finset.Ico (M + 1) N,
          |(∑ k ∈ Finset.Ioc M n, c k) * (f n - f (n + 1))| ≤ B * (f n - f (n + 1)) := by
        intro n hn
        simp only [Finset.mem_Ico] at hn
        have hd : (0 : ℝ) ≤ f n - f (n + 1) := by linarith [hanti n (by omega : M < n)]
        rw [abs_mul, abs_of_nonneg hd]
        exact mul_le_mul_of_nonneg_right (hpart n) hd
      refine le_trans (Finset.sum_le_sum hb) ?_
      rw [← Finset.mul_sum, sum_Ico_sub_succ f (show M + 1 ≤ N by omega)]
    calc |(∑ n ∈ Finset.Ioc M N, c n) * f N
            + ∑ n ∈ Finset.Ico (M + 1) N, (∑ k ∈ Finset.Ioc M n, c k) * (f n - f (n + 1))|
        ≤ B * f N + B * (f (M + 1) - f N) := le_trans (abs_add_le _ _) (add_le_add h1 h2)
      _ = B * f (M + 1) := by ring
end FactorialHypergraph
