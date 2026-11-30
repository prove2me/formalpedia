-- Prove2me | solution 1 for FactorialHypergraph.mertensRoots_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:18:14.80428+00:00
-- url     : https://prove2.me/submissions/29b59b30-872a-45d4-94de-5a77f9ce7410

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Theorems.hex_ea.hex_09.Thm_FactorialHypergraph_rootCount_eq_one_add_chi5
import Theorems.hex_0f.hex_5f.Thm_FactorialHypergraph_abs_U_le
import Theorems.hex_f6.hex_0a.Thm_FactorialHypergraph_chi5_nonneg_one_add
import Theorems.hex_35.hex_9b.Thm_FactorialHypergraph_chi5_one_add_le_two
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE
import Theorems.hex_6d.hex_63.Thm_FactorialHypergraph_sum_log_div_mul_pred_bounded
import Theorems.hex_68.hex_08.Thm_FactorialHypergraph_sum_vonMangoldt_div_le


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ p ∈ primesLE N, (rootCount p : ℝ) * Real.log p / ((p : ℝ) - 1)
        ≤ Real.log N + C := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := sum_log_div_mul_pred_bounded
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨(Real.log 4 + 4) + 12 * (2 + 2 * (Real.log 4 + 4)) + 2 * C₂, by nlinarith, ?_⟩
  intro N hN
  -- split each term into the main part and the correction
  have hsplit : ∑ p ∈ primesLE N, (rootCount p : ℝ) * Real.log p / ((p : ℝ) - 1)
      = (∑ p ∈ primesLE N, (1 + chi5 p) * (Real.log p / p))
        + ∑ p ∈ primesLE N, (1 + chi5 p) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpN, hpp⟩ := mem_primesLE.mp hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [rootCount_eq_one_add_chi5 hpp]
    field_simp
    ring
  -- the correction is bounded
  have hcorr : ∑ p ∈ primesLE N, (1 + chi5 p) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1)))
      ≤ 2 * C₂ := by
    have hle : ∀ p ∈ primesLE N,
        (1 + chi5 p) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1)))
          ≤ 2 * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      obtain ⟨hpN, hpp⟩ := mem_primesLE.mp hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hnn : 0 ≤ Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have h1 : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by linarith)
        have h2 : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
        positivity
      exact mul_le_mul_of_nonneg_right (chi5_one_add_le_two p) hnn
    calc ∑ p ∈ primesLE N, (1 + chi5 p) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1)))
        ≤ ∑ p ∈ primesLE N, 2 * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.sum_le_sum hle
      _ = 2 * ∑ p ∈ primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * C₂ := by linarith [hC₂ N]
  -- the main part is dominated by the von Mangoldt sum
  have hsub : primesLE N ⊆ Finset.Icc 1 N := by
    intro p hp
    obtain ⟨hpN, hpp⟩ := mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hpp.one_lt.le.trans' (by norm_num), hpN⟩
  have hmain : ∑ p ∈ primesLE N, (1 + chi5 p) * (Real.log p / p)
      ≤ ∑ n ∈ Finset.Icc 1 N, (1 + chi5 n) * (ArithmeticFunction.vonMangoldt n / n) := by
    have heq : ∑ p ∈ primesLE N, (1 + chi5 p) * (Real.log p / p)
        = ∑ p ∈ primesLE N, (1 + chi5 p) * (ArithmeticFunction.vonMangoldt p / p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hpN, hpp⟩ := mem_primesLE.mp hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpp]
    rw [heq]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ?_
    have h1 : 0 ≤ 1 + chi5 n := chi5_nonneg_one_add n
    have h2 : 0 ≤ ArithmeticFunction.vonMangoldt n / n := by
      have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      positivity
    exact mul_nonneg h1 h2
  -- expand the von Mangoldt sum
  have hexp : ∑ n ∈ Finset.Icc 1 N, (1 + chi5 n) * (ArithmeticFunction.vonMangoldt n / n)
      = (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / n) + U N := by
    rw [U, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hU : U N ≤ 12 * (2 + 2 * (Real.log 4 + 4)) :=
    le_trans (le_abs_self _) (abs_U_le N)
  have hmertens := sum_vonMangoldt_div_le (N := N) (by omega)
  rw [hsplit]
  linarith [hmain, hexp ▸ hmain, hcorr, hU, hmertens]
end FactorialHypergraph
