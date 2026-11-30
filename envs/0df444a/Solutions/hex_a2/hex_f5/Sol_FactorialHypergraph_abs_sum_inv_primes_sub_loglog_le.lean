-- Prove2me | solution 1 for FactorialHypergraph.abs_sum_inv_primes_sub_loglog_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:33:27.408298+00:00
-- url     : https://prove2.me/submissions/652e7d0a-fd17-4685-89fa-157d3e959c98

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_8c.hex_0a.Thm_FactorialHypergraph_abs_primeLogSum_sub_log_le
import Theorems.hex_7a.hex_1e.Thm_FactorialHypergraph_sum_cPrime
import Theorems.hex_8c.hex_36.Thm_FactorialHypergraph_log_pos_of_two_le
import Theorems.hex_36.hex_17.Thm_FactorialHypergraph_log_two_le_log
import Theorems.hex_36.hex_57.Thm_FactorialHypergraph_invLog_nonneg
import Theorems.hex_0f.hex_85.Thm_FactorialHypergraph_invLog_antitone
import Theorems.hex_a8.hex_1a.Thm_FactorialHypergraph_sum_cPrime_invLog
import Theorems.hex_a1.hex_9d.Thm_FactorialHypergraph_term_le_loglog_diff
import Theorems.hex_52.hex_e2.Thm_FactorialHypergraph_loglog_diff_le_term
import Theorems.hex_1d.hex_80.Thm_FactorialHypergraph_sum_inv_sq_Ico_le
import Theorems.hex_50.hex_24.Thm_FactorialHypergraph_sum_Ico_sub_succ
import Theorems.hex_69.hex_94.Thm_FactorialHypergraph_sum_Ioc_by_parts


set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      |(∑ p ∈ primesLE N, (1 : ℝ) / p) - Real.log (Real.log N)| ≤ C := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := abs_primeLogSum_sub_log_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + 2 * C₁ / Real.log 2 + |Real.log (Real.log 2)| + 1 / (Real.log 2) ^ 2, by positivity,
    ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by omega
  have hlogN : 0 < Real.log N := log_pos_of_two_le hN
  have hlogN2 : Real.log 2 ≤ Real.log N := log_two_le_log hN
  -- summation by parts
  have hparts := sum_Ioc_by_parts cPrime invLog 1 hN1
  rw [sum_cPrime_invLog N, sum_cPrime N] at hparts
  have hparts' : (∑ p ∈ primesLE N, (1 : ℝ) / p)
      = primeLogSum N * invLog N
        + ∑ n ∈ Finset.Ico 2 N, primeLogSum n * (invLog n - invLog (n + 1)) := by
    have hidx : Finset.Ico (1 + 1) N = Finset.Ico 2 N := by norm_num
    rw [hparts, hidx]
    congr 1
    exact Finset.sum_congr rfl fun n _ => by rw [sum_cPrime n]
  -- the boundary term
  have hbound : |primeLogSum N * invLog N - 1| ≤ C₁ / Real.log 2 := by
    have h1 := hC₁ N hN1
    have hrw : primeLogSum N * invLog N - 1 = (primeLogSum N - Real.log N) / Real.log N := by
      rw [invLog]
      field_simp
    rw [hrw, abs_div, abs_of_pos hlogN, div_le_div_iff₀ hlogN hlog2]
    nlinarith [abs_nonneg (primeLogSum N - Real.log N)]
  -- split the main sum
  have hsplit : ∑ n ∈ Finset.Ico 2 N, primeLogSum n * (invLog n - invLog (n + 1))
      = ∑ n ∈ Finset.Ico 2 N, Real.log n * (invLog n - invLog (n + 1))
        + ∑ n ∈ Finset.Ico 2 N,
            (primeLogSum n - Real.log n) * (invLog n - invLog (n + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  -- the error sum
  have hE : |∑ n ∈ Finset.Ico 2 N,
      (primeLogSum n - Real.log n) * (invLog n - invLog (n + 1))| ≤ C₁ / Real.log 2 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hb : ∀ n ∈ Finset.Ico 2 N,
        |(primeLogSum n - Real.log n) * (invLog n - invLog (n + 1))|
          ≤ C₁ * (invLog n - invLog (n + 1)) := by
      intro n hn
      simp only [Finset.mem_Ico] at hn
      have hd : (0 : ℝ) ≤ invLog n - invLog (n + 1) := by
        linarith [invLog_antitone (show 2 ≤ n from hn.1)]
      rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (hC₁ n (by omega)) hd
    refine le_trans (Finset.sum_le_sum hb) ?_
    rw [← Finset.mul_sum, sum_Ico_sub_succ invLog hN]
    have hIN : 0 ≤ invLog N := invLog_nonneg hN
    have hI2 : invLog 2 = 1 / Real.log 2 := by rw [invLog]; norm_num
    rw [hI2]
    have : C₁ * (1 / Real.log 2 - invLog N) ≤ C₁ * (1 / Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₁0
    calc C₁ * (1 / Real.log 2 - invLog N) ≤ C₁ * (1 / Real.log 2) := this
      _ = C₁ / Real.log 2 := by ring
  -- the telescoping main term
  have htel : ∑ n ∈ Finset.Ico 2 N,
      (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log n))
        = Real.log (Real.log N) - Real.log (Real.log 2) := by
    have h := sum_Ico_sub_succ (fun m : ℕ => -Real.log (Real.log m)) hN
    calc ∑ n ∈ Finset.Ico 2 N, (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log n))
        = ∑ n ∈ Finset.Ico 2 N,
            ((fun m : ℕ => -Real.log (Real.log m)) n
              - (fun m : ℕ => -Real.log (Real.log m)) (n + 1)) :=
          Finset.sum_congr rfl fun n _ => by simp; ring
      _ = -Real.log (Real.log 2) - -Real.log (Real.log N) := h
      _ = Real.log (Real.log N) - Real.log (Real.log 2) := by
          norm_num
          ring
  have hM1 : ∑ n ∈ Finset.Ico 2 N, Real.log n * (invLog n - invLog (n + 1))
      ≤ Real.log (Real.log N) - Real.log (Real.log 2) := by
    rw [← htel]
    exact Finset.sum_le_sum fun n hn => term_le_loglog_diff (Finset.mem_Ico.mp hn).1
  have hM2 : Real.log (Real.log N) - Real.log (Real.log 2) - 1 / (Real.log 2) ^ 2
      ≤ ∑ n ∈ Finset.Ico 2 N, Real.log n * (invLog n - invLog (n + 1)) := by
    have h := Finset.sum_le_sum
      (fun n (hn : n ∈ Finset.Ico 2 N) => loglog_diff_le_term (Finset.mem_Ico.mp hn).1)
    rw [Finset.sum_add_distrib, htel] at h
    have herr : ∑ n ∈ Finset.Ico 2 N, (1 / (n : ℝ) ^ 2) / (Real.log 2) ^ 2
        ≤ 1 / (Real.log 2) ^ 2 := by
      have hrw : ∑ n ∈ Finset.Ico 2 N, (1 / (n : ℝ) ^ 2) / (Real.log 2) ^ 2
          = (∑ n ∈ Finset.Ico 2 N, (1 / (n : ℝ) ^ 2)) / (Real.log 2) ^ 2 := by
        rw [Finset.sum_div]
      rw [hrw]
      have hden : (0 : ℝ) < (Real.log 2) ^ 2 := by positivity
      rw [div_le_div_iff₀ hden hden]
      nlinarith [sum_inv_sq_Ico_le N]
    linarith
  -- combine
  rw [hparts', hsplit, abs_le]
  have h1 := abs_le.mp hbound
  have h2 := abs_le.mp hE
  have h3 : -|Real.log (Real.log 2)| ≤ Real.log (Real.log 2) := neg_abs_le _
  have h4 : Real.log (Real.log 2) ≤ |Real.log (Real.log 2)| := le_abs_self _
  have h5 : (0 : ℝ) ≤ 1 / (Real.log 2) ^ 2 := by positivity
  have hdouble : 2 * C₁ / Real.log 2 = C₁ / Real.log 2 + C₁ / Real.log 2 := by ring
  constructor <;> linarith
end FactorialHypergraph
