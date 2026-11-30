-- Prove2me | solution 1 for FactorialHypergraph.prime_supply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:32:36.21925+00:00
-- url     : https://prove2.me/submissions/2a0dc426-f61a-4259-8212-7079dee73d24

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Theorems.hex_98.hex_b9.Thm_FactorialHypergraph_chebyshev_log_lower
import Theorems.hex_83.hex_1f.Thm_FactorialHypergraph_piCard_le_add_primesIn
import Theorems.hex_31.hex_00.Thm_FactorialHypergraph_piCard_mono
import Theorems.hex_e4.hex_f2.Thm_FactorialHypergraph_log_le_two_sqrt


set_option autoImplicit true
open FactorialHypergraph
open Finset
set_option maxHeartbeats 1000000
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      2 * L ≤ (primesIn L ⌈20 * (L : ℝ) * Real.log L⌉₊).card := by
  refine ⟨⌈Real.exp 100⌉₊, ?_⟩
  intro L hL
  have hexpL : Real.exp 100 ≤ (L : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hL)
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hexpL
  have hlogL : (100 : ℝ) ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) hexpL
    rwa [Real.log_exp] at this
  have hL100 : (100 : ℝ) ≤ (L : ℝ) := by
    have h1 : (100 : ℝ) ≤ Real.exp 100 := by
      have := Real.add_one_le_exp (100 : ℝ)
      linarith
    linarith
  set t : ℝ := Real.log L with ht
  set B : ℕ := ⌈20 * (L : ℝ) * t⌉₊ with hB
  have hBlow : 20 * (L : ℝ) * t ≤ (B : ℝ) := Nat.le_ceil _
  have hBup : (B : ℝ) < 20 * (L : ℝ) * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hLt : (10000 : ℝ) ≤ (L : ℝ) * t := by nlinarith
  have hBbig : (200000 : ℝ) ≤ (B : ℝ) := by nlinarith
  have hBnat : 8 ≤ B := by
    by_contra hcon
    push_neg at hcon
    have : (B : ℝ) < 8 := by exact_mod_cast hcon
    linarith
  set n : ℕ := B / 2 with hn
  have hn2 : 2 * n ≤ B := by omega
  have hn2' : B ≤ 2 * n + 1 := by omega
  have hn4 : 4 ≤ n := by omega
  have hnR : (10 : ℝ) * (L : ℝ) * t - 1 ≤ (n : ℝ) := by
    have h1 : ((2 * n : ℕ) : ℝ) ≥ (B : ℝ) - 1 := by
      have : (B : ℕ) ≤ 2 * n + 1 := hn2'
      have hcast : ((B : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    push_cast at h1
    linarith
  have h2nup : ((2 * n : ℕ) : ℝ) ≤ 21 * (L : ℝ) * t := by
    have h1 : ((2 * n : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hn2
    nlinarith
  have h2npos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
    have : (0 : ℕ) < 2 * n := by omega
    exact_mod_cast this
  -- `log (2n) ≤ 3 log L`
  have hlog21 : Real.log 21 ≤ 20 := by
    have := Real.log_le_sub_one_of_pos (x := (21 : ℝ)) (by norm_num)
    linarith
  have hloglog : Real.log t ≤ 2 * Real.sqrt t := log_le_two_sqrt (by linarith)
  have hsqrt : Real.sqrt t ≤ t / 10 := by
    have hts : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
    have h100 : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h10 : (10 : ℝ) ≤ Real.sqrt t := by
      have := Real.sqrt_le_sqrt (show (100 : ℝ) ≤ t by linarith)
      rwa [h100] at this
    nlinarith [hts, h10]
  have hlog2n : Real.log ((2 * n : ℕ) : ℝ) ≤ 3 * t := by
    have h1 : Real.log ((2 * n : ℕ) : ℝ) ≤ Real.log (21 * (L : ℝ) * t) :=
      Real.log_le_log h2npos h2nup
    have h2 : Real.log (21 * (L : ℝ) * t) = Real.log 21 + t + Real.log t := by
      rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (ne_of_gt hLpos)]
    linarith
  have hlog2npos : (0 : ℝ) < Real.log ((2 * n : ℕ) : ℝ) := by
    refine Real.log_pos ?_
    have : (2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      have : (2 : ℕ) ≤ 2 * n := by omega
      exact_mod_cast this
    linarith
  have hlogn : Real.log (n : ℝ) ≤ 3 * t := by
    have h1 : (n : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      have : n ≤ 2 * n := by omega
      exact_mod_cast this
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have : (0 : ℕ) < n := by omega
      exact_mod_cast this
    exact le_trans (Real.log_le_log hnpos h1) hlog2n
  -- the Chebyshev bound
  have hchev := chebyshev_log_lower hn4
  have hlog4 : (1.38 : ℝ) ≤ Real.log 4 := by
    have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    linarith
  set P : ℕ := piCard (2 * n) with hP
  have hPnn : (0 : ℝ) ≤ (P : ℝ) := by positivity
  -- `P > 3L + 1`
  have hkey : (3 * (L : ℝ) + 1) * (3 * t) < (n : ℝ) * Real.log 4 - Real.log n := by
    have h1 : (10 * (L : ℝ) * t - 1) * 1.38 ≤ (n : ℝ) * Real.log 4 := by
      have hnpos : (0 : ℝ) ≤ (n : ℝ) := by positivity
      nlinarith [hnR, hlog4]
    nlinarith [hLt, hlogL, hL100]
  have hPbig : (3 * (L : ℝ) + 1) < (P : ℝ) := by
    have h1 : (P : ℝ) * Real.log ((2 * n : ℕ) : ℝ) > (n : ℝ) * Real.log 4 - Real.log n := by
      linarith [hchev]
    have h2 : (P : ℝ) * Real.log ((2 * n : ℕ) : ℝ) ≤ (P : ℝ) * (3 * t) :=
      mul_le_mul_of_nonneg_left hlog2n hPnn
    have h3 : (3 * (L : ℝ) + 1) * (3 * t) < (P : ℝ) * (3 * t) := by linarith
    have h4 : (0 : ℝ) < 3 * t := by linarith
    exact lt_of_mul_lt_mul_right (by linarith [h3]) (le_of_lt h4)
  have hPnat : 3 * L + 1 ≤ P := by
    have : ((3 * L + 1 : ℕ) : ℝ) < (P : ℝ) := by push_cast; linarith
    exact_mod_cast le_of_lt this
  -- conclude
  have hmono : P ≤ piCard B := piCard_mono hn2
  have hcount := piCard_le_add_primesIn L B
  omega
end FactorialHypergraph
