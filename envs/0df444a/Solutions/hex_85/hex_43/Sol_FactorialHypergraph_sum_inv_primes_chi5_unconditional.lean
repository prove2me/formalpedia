-- Prove2me | solution 1 for FactorialHypergraph.sum_inv_primes_chi5_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:47:20.339442+00:00
-- url     : https://prove2.me/submissions/ac002cd1-7cbd-4bb6-8b66-7dc4397a8b91

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_47.hex_2f.Thm_FactorialHypergraph_abs_sum_chi5_div_primes_le
import Theorems.hex_a2.hex_f5.Thm_FactorialHypergraph_abs_sum_inv_primes_sub_loglog_le
import Theorems.hex_b3.hex_c2.Thm_FactorialHypergraph_chi5_values
import Theorems.hex_90.hex_38.Thm_FactorialHypergraph_eq_five_of_chi5_eq_zero
import Theorems.hex_93.hex_e7.Thm_FactorialHypergraph_chi5_five
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE


set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N →
      |(∑ p ∈ Finset.Icc 1 N with (Nat.Prime p ∧ chi5 p = 1), (1 : ℝ) / p)
        - Real.log (Real.log N) / 2| ≤ C := by
  classical
  obtain ⟨C₁, hC₁0, hC₁⟩ := abs_sum_inv_primes_sub_loglog_le
  obtain ⟨C₂, hC₂0, hC₂⟩ := abs_sum_chi5_div_primes_le
  refine ⟨C₁ / 2 + C₂ / 2 + 1 / 10, by positivity, ?_⟩
  intro N hN
  have hfilter : (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ chi5 p = 1)
      = (primesLE N).filter (fun p => chi5 p = 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_primesLE]
    constructor
    · rintro ⟨⟨_, h2⟩, hp, hchi⟩; exact ⟨⟨h2, hp⟩, hchi⟩
    · rintro ⟨⟨h1, hp⟩, hchi⟩; exact ⟨⟨hp.one_lt.le.trans' (by norm_num), h1⟩, hp, hchi⟩
  rw [hfilter, Finset.sum_filter]
  have hpt : ∀ p ∈ primesLE N, (if chi5 p = 1 then (1 : ℝ) / p else 0)
      = 1 / 2 * ((1 : ℝ) / p) + 1 / 2 * (chi5 p / p) - (if p = 5 then (1 : ℝ) / 10 else 0) := by
    intro p hp
    obtain ⟨hpN, hpp⟩ := mem_primesLE.mp hp
    rcases chi5_values p with h | h | h
    · have hp5 : p ≠ 5 := by
        intro h5; rw [h5, chi5_five] at h; norm_num at h
      rw [if_pos h, if_neg hp5, h]
      ring
    · have hp5 : p ≠ 5 := by
        intro h5; rw [h5, chi5_five] at h; norm_num at h
      rw [if_neg (by rw [h]; norm_num), if_neg hp5, h]
      ring
    · have hp5 : p = 5 := eq_five_of_chi5_eq_zero hpp h
      rw [if_neg (by rw [h]; norm_num), if_pos hp5, h, hp5]
      norm_num
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hδ : ∑ p ∈ primesLE N, (if p = 5 then (1 : ℝ) / 10 else 0)
      = if 5 ∈ primesLE N then (1 : ℝ) / 10 else 0 := by
    simp
  have hδ0 : 0 ≤ ∑ p ∈ primesLE N, (if p = 5 then (1 : ℝ) / 10 else 0) := by
    rw [hδ]; split_ifs <;> norm_num
  have hδ1 : ∑ p ∈ primesLE N, (if p = 5 then (1 : ℝ) / 10 else 0) ≤ 1 / 10 := by
    rw [hδ]; split_ifs <;> norm_num
  have h1 := abs_le.mp (hC₁ N (by omega))
  have h2 := abs_le.mp (hC₂ N)
  have hchi : ∑ p ∈ primesLE N, chi5 p / (p : ℝ) = ∑ p ∈ primesLE N, chi5 p / p := rfl
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
end FactorialHypergraph
