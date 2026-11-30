-- Prove2me | solution 1 for FactorialHypergraph.MertensSecond.sum_vonMangoldt_div_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:00:40.998193+00:00
-- url     : https://prove2.me/submissions/a5e94791-12bd-4810-b0aa-0d1396715737

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_2f.hex_a4.Thm_FactorialHypergraph_sum_log_eq_log_factorial
import Theorems.hex_6f.hex_cb.Thm_FactorialHypergraph_log_factorial_ge
import Theorems.hex_13.hex_81.Thm_FactorialHypergraph_sum_log_eq_sum_vonMangoldt_mul_floor


set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ n ∈ Finset.Icc 1 N, vonMangoldt n / n := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlow : (N : ℝ) * Real.log N - N ≤ ∑ n ∈ Finset.Icc 1 N, Real.log n := by
    rw [sum_log_eq_log_factorial N]
    exact log_factorial_ge N
  have hup : ∑ n ∈ Finset.Icc 1 N, Real.log n
      ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, vonMangoldt n / n := by
    rw [sum_log_eq_sum_vonMangoldt_mul_floor N, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    simp only [Finset.mem_Icc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    have hΛ : 0 ≤ vonMangoldt d := vonMangoldt_nonneg
    have hfloor : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
      rw [le_div_iff₀ hd0]
      have h : (N / d : ℕ) * d ≤ N := by
        simpa [Nat.mul_comm] using Nat.div_mul_le_self N d
      exact_mod_cast h
    calc vonMangoldt d * ((N / d : ℕ) : ℝ)
        ≤ vonMangoldt d * ((N : ℝ) / d) := mul_le_mul_of_nonneg_left hfloor hΛ
      _ = (N : ℝ) * (vonMangoldt d / d) := by ring
  have key : (N : ℝ) * (Real.log N - 1)
      ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, vonMangoldt n / n := by nlinarith
  exact le_of_mul_le_mul_left key hN0
end FactorialHypergraph
