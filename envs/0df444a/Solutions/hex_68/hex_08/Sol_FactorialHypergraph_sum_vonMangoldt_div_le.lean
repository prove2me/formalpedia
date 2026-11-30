-- Prove2me | solution 1 for FactorialHypergraph.sum_vonMangoldt_div_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:02:51.150963+00:00
-- url     : https://prove2.me/submissions/b49b9129-6f66-48ce-873b-8e66100de64e

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Theorems.hex_13.hex_81.Thm_FactorialHypergraph_sum_log_eq_sum_vonMangoldt_mul_floor
import Theorems.hex_71.hex_25.Thm_FactorialHypergraph_sum_vonMangoldt_le

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / n
      ≤ Real.log N + (Real.log 4 + 4) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hup : ∑ n ∈ Finset.Icc 1 N, Real.log n ≤ (N : ℝ) * Real.log N := by
    calc ∑ n ∈ Finset.Icc 1 N, Real.log n ≤ ∑ _n ∈ Finset.Icc 1 N, Real.log N := by
          refine Finset.sum_le_sum fun n hn => ?_
          simp only [Finset.mem_Icc] at hn
          exact Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)
      _ = (N : ℝ) * Real.log N := by simp [Nat.card_Icc]
  have hlow : (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / n)
      - (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n)
      ≤ ∑ n ∈ Finset.Icc 1 N, Real.log n := by
    rw [sum_log_eq_sum_vonMangoldt_mul_floor N, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    simp only [Finset.mem_Icc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    have hnat : N < d * (N / d) + d := by
      have h1 := Nat.div_add_mod N d
      have h2 : N % d < d := Nat.mod_lt _ (by omega)
      omega
    have hlt : (N : ℝ) < (d : ℝ) * ((N / d : ℕ) : ℝ) + d := by exact_mod_cast hnat
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
    have hkey : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
      rw [div_sub_one hd0.ne', div_le_iff₀ hd0]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hkey hΛ
    calc (N : ℝ) * (ArithmeticFunction.vonMangoldt d / d) - ArithmeticFunction.vonMangoldt d
        = ArithmeticFunction.vonMangoldt d * ((N : ℝ) / d - 1) := by field_simp
      _ ≤ ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := hmul
  have hc := sum_vonMangoldt_le N
  have key : (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / n)
      ≤ (N : ℝ) * (Real.log N + (Real.log 4 + 4)) := by nlinarith
  exact le_of_mul_le_mul_left key hN0
end FactorialHypergraph
