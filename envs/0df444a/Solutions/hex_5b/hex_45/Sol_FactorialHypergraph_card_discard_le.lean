-- Prove2me | solution 1 for FactorialHypergraph.card_discard_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:02:00.461465+00:00
-- url     : https://prove2.me/submissions/c6ce47bb-61df-47bf-a3d2-969faac8e3ed

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_19.hex_73.Thm_FactorialHypergraph_card_small_largest_prime_factor_le


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {N y : ℕ} {c kap : ℝ} (hc : 8 ≤ c) (hkap : 0 ≤ kap)
    (hlogN : 9 ≤ Real.log N) (hNy : N ≤ y)
    (hy : (y : ℝ) ≤ (N : ℝ) * Real.log N / c)
    (hpi : ((primesLE y).card : ℝ) ≤ kap * (y : ℝ) / Real.log y) :
    ((discardSet N y).card : ℝ) ≤ (2 * kap / c) * (N : ℝ) := by
  classical
  have hcpos : (0 : ℝ) < c := by linarith
  have hN10 : (10 : ℝ) ≤ (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hlogN; simp at hlogN; linarith
    · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast h
      have := Real.log_le_sub_one_of_pos hNpos
      linarith
  have hNposR : (0 : ℝ) < (N : ℝ) := by linarith
  have hyR : (N : ℝ) ≤ (y : ℝ) := by exact_mod_cast hNy
  have hypos : (0 : ℝ) < (y : ℝ) := by linarith
  have hlogy : Real.log N ≤ Real.log y := Real.log_le_log hNposR hyR
  have hlogypos : (0 : ℝ) < Real.log y := by linarith
  have hnat : (discardSet N y).card ≤ 2 * (primesLE y).card :=
    card_small_largest_prime_factor_le N y
  have hcast : ((discardSet N y).card : ℝ) ≤ 2 * ((primesLE y).card : ℝ) := by
    exact_mod_cast hnat
  have hratio : (y : ℝ) / Real.log y ≤ (N : ℝ) / c := by
    have h1 : (y : ℝ) / Real.log y ≤ (y : ℝ) / Real.log N :=
      div_le_div_of_nonneg_left (le_of_lt hypos) (by linarith) hlogy
    have h2 : (y : ℝ) / Real.log N ≤ ((N : ℝ) * Real.log N / c) / Real.log N := by
      gcongr
    have h3 : ((N : ℝ) * Real.log N / c) / Real.log N = (N : ℝ) / c := by
      field_simp
    linarith
  have hfinal : ((primesLE y).card : ℝ) ≤ kap * ((N : ℝ) / c) := by
    refine le_trans hpi ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hratio hkap
  have heq : (2 * kap / c) * (N : ℝ) = 2 * (kap * ((N : ℝ) / c)) := by
    field_simp
  linarith
end FactorialHypergraph
