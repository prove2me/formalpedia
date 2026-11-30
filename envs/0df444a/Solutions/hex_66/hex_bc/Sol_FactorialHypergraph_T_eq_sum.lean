-- Prove2me | solution 1 for FactorialHypergraph.T_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:45:59.352211+00:00
-- url     : https://prove2.me/submissions/4a3e102b-0f45-41a9-8fb3-31a455921b05

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Theorems.hex_7d.hex_2b.Thm_FactorialHypergraph_chi5_mul
import Theorems.hex_ab.hex_06.Thm_FactorialHypergraph_sum_Icc_divisors_swap


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    T N = ∑ d ∈ Finset.Icc 1 N,
      (chi5 d * ArithmeticFunction.vonMangoldt d / d) * S (N / d) := by
  have h := sum_Icc_divisors_swap N
    (fun d m => (chi5 d * ArithmeticFunction.vonMangoldt d / d) * (chi5 m / m))
  rw [show (∑ d ∈ Finset.Icc 1 N,
      (chi5 d * ArithmeticFunction.vonMangoldt d / d) * S (N / d))
      = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
        (chi5 d * ArithmeticFunction.vonMangoldt d / d) * (chi5 m / m) from
    Finset.sum_congr rfl fun d _ => by rw [S, Finset.mul_sum], ← h, T]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.mem_Icc] at hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
  have hterm : ∀ d ∈ n.divisors,
      (chi5 d * ArithmeticFunction.vonMangoldt d / d) * (chi5 (n / d) / ((n / d : ℕ) : ℝ))
        = (chi5 n / n) * ArithmeticFunction.vonMangoldt d := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd.1
    have hchi : chi5 d * chi5 (n / d) = chi5 n := by rw [← chi5_mul, hmul]
    have hcast : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) hmul
    have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
    have hnd0 : (0 : ℝ) < ((n / d : ℕ) : ℝ) := by
      have : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd.1) hd0
      exact_mod_cast this
    field_simp
    linear_combination (ArithmeticFunction.vonMangoldt d * (n : ℝ)) * hchi
      - (ArithmeticFunction.vonMangoldt d * chi5 n) * hcast
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ArithmeticFunction.vonMangoldt_sum]
  ring
end FactorialHypergraph
