-- Prove2me | solution 1 for FactorialHypergraph.sum_rootCount_div_sqrt_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:44:52.352782+00:00
-- url     : https://prove2.me/submissions/c779156a-9a21-42be-a271-40e3f997947d

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Theorems.hex_9f.hex_34.Thm_FactorialHypergraph_sum_inv_sqrt_le
import Theorems.hex_51.hex_1b.Thm_FactorialHypergraph_sum_inv_le_one_add_log
import Theorems.hex_58.hex_8e.Thm_FactorialHypergraph_rootCount_le_card_divisors
import Theorems.hex_ab.hex_06.Thm_FactorialHypergraph_sum_Icc_divisors_swap


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (rootCount m : ℝ) / Real.sqrt m
      ≤ 2 * Real.sqrt N * (1 + Real.log N) := by
  classical
  set g : ℕ → ℕ → ℝ := fun d m => 1 / (Real.sqrt d * Real.sqrt m) with hg
  have hstep1 : ∀ n ∈ Finset.Icc 1 N, (rootCount n : ℝ) / Real.sqrt n
      ≤ ∑ d ∈ n.divisors, g d (n / d) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hterm : ∀ d ∈ n.divisors, g d (n / d) = 1 / Real.sqrt n := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      have hdd : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hd.1]
      rw [hg]
      simp only
      rw [← Real.sqrt_mul (by positivity), hdd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn0)),
      mul_one_div, div_mul_cancel₀]
    · exact_mod_cast rootCount_le_card_divisors hn0
    · exact (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn0)).ne'
  calc ∑ m ∈ Finset.Icc 1 N, (rootCount m : ℝ) / Real.sqrt m
      ≤ ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, g d (n / d) := Finset.sum_le_sum hstep1
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), g d m := sum_Icc_divisors_swap N g
    _ ≤ ∑ d ∈ Finset.Icc 1 N, 2 * Real.sqrt N * (1 / (d : ℝ)) := by
        refine Finset.sum_le_sum ?_
        intro d hd
        simp only [Finset.mem_Icc] at hd
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd.1
        have hsd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr hd0
        have he : ∑ m ∈ Finset.Icc 1 (N / d), g d m
            = (1 / Real.sqrt d) * ∑ m ∈ Finset.Icc 1 (N / d), 1 / Real.sqrt m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [hg]; simp only; rw [one_div, one_div, one_div, mul_inv]
        have h1 : ∑ m ∈ Finset.Icc 1 (N / d), 1 / Real.sqrt m ≤ 2 * Real.sqrt ((N / d : ℕ)) :=
          sum_inv_sqrt_le (N / d)
        have h2 : Real.sqrt ((N / d : ℕ)) ≤ Real.sqrt N / Real.sqrt d := by
          rw [← Real.sqrt_div (by positivity)]
          exact Real.sqrt_le_sqrt Nat.cast_div_le
        have hdd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd0.le
        have hsdne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt hsd
        rw [he]
        calc (1 / Real.sqrt d) * ∑ m ∈ Finset.Icc 1 (N / d), 1 / Real.sqrt m
            ≤ (1 / Real.sqrt d) * (2 * Real.sqrt ((N / d : ℕ))) := by
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (1 / Real.sqrt d) * (2 * (Real.sqrt N / Real.sqrt d)) := by
              have : (0 : ℝ) ≤ 1 / Real.sqrt d := by positivity
              nlinarith
          _ = 2 * Real.sqrt N * (1 / (d : ℝ)) := by
              field_simp
              linear_combination (-Real.sqrt (N : ℝ)) * hdd
    _ = 2 * Real.sqrt N * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 2 * Real.sqrt N * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log N) (by positivity)
end FactorialHypergraph
