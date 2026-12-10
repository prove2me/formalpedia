-- Prove2me | solution 1 for HypergraphBlowupCore.lagrange_and_cauchy_schwarz_any_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:15:15.403161+00:00
-- url     : https://prove2.me/submissions/f20c6852-b354-43a0-af55-1892676fbcd2

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM
import Theorems.hex_bf.hex_12.Thm_HypergraphBlowupCore_sumInt_add
import Theorems.hex_f1.hex_93.Thm_HypergraphBlowupCore_sumInt_congr
import Theorems.hex_07.hex_dc.Thm_HypergraphBlowupCore_sumInt_mul_left
import Theorems.hex_e7.hex_11.Thm_HypergraphBlowupCore_sumInt_nonneg
import Theorems.hex_9a.hex_41.Thm_HypergraphBlowupCore_sumInt_sub
import Theorems.hex_80.hex_a0.Thm_HypergraphBlowupCore_sumInt_swap

open HypergraphBlowupCore

theorem solution (n : Nat) (a b : Fin n → Int) :
    let SA := sumInt n (fun i => a i * a i)
    let SB := sumInt n (fun i => b i * b i)
    let SAB := sumInt n (fun i => a i * b i)
    (sumInt n (fun i => sumInt n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      2 * (SA * SB - SAB * SAB)) ∧
    (SAB * SAB ≤ SA * SB) := by
  dsimp only
  have hlag :
      sumInt n (fun i => sumInt n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      2 * (sumInt n (fun i => a i * a i) * sumInt n (fun i => b i * b i) -
           sumInt n (fun i => a i * b i) * sumInt n (fun i => a i * b i)) := by
    -- Expand (a_i b_j - a_j b_i)^2 = (a_i^2 b_j^2 + a_j^2 b_i^2) - 2 (a_i b_i)(a_j b_j)
    have hexp :
        sumInt n (fun i => sumInt n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
        sumInt n (fun i => sumInt n (fun j =>
          ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
          2 * ((a i * b i) * (a j * b j)))) := by
      apply sumInt_congr; intro i
      apply sumInt_congr; intro j
      grind
    rw [hexp]
    have hsplit1 :
        sumInt n (fun i => sumInt n (fun j =>
          ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
          2 * ((a i * b i) * (a j * b j)))) =
        (sumInt n (fun i => sumInt n (fun j => (a i * a i) * (b j * b j))) +
         sumInt n (fun i => sumInt n (fun j => (a j * a j) * (b i * b i)))) -
        sumInt n (fun i => sumInt n (fun j => 2 * ((a i * b i) * (a j * b j)))) := by
      rw [← sumInt_add, ← sumInt_sub]
      apply sumInt_congr; intro i
      rw [← sumInt_add, ← sumInt_sub]
    rw [hsplit1]
    have ht1 :
        sumInt n (fun i => sumInt n (fun j => (a i * a i) * (b j * b j))) =
        sumInt n (fun i => a i * a i) * sumInt n (fun j => b j * b j) := by
      have hi : sumInt n (fun i => sumInt n (fun j => (a i * a i) * (b j * b j))) =
                sumInt n (fun i => (a i * a i) * sumInt n (fun j => b j * b j)) := by
        apply sumInt_congr; intro i; exact sumInt_mul_left n _ _
      rw [hi]
      have hc : sumInt n (fun i => (a i * a i) * sumInt n (fun j => b j * b j)) =
                sumInt n (fun i => sumInt n (fun j => b j * b j) * (a i * a i)) := by
        apply sumInt_congr; intro i; exact Int.mul_comm _ _
      rw [hc, sumInt_mul_left, Int.mul_comm]
    have ht2 :
        sumInt n (fun i => sumInt n (fun j => (a j * a j) * (b i * b i))) =
        sumInt n (fun i => a i * a i) * sumInt n (fun j => b j * b j) := by
      rw [sumInt_swap]
      exact ht1
    have ht3 :
        sumInt n (fun i => sumInt n (fun j => 2 * ((a i * b i) * (a j * b j)))) =
        2 * (sumInt n (fun i => a i * b i) * sumInt n (fun j => a j * b j)) := by
      have h2l : sumInt n (fun i => sumInt n (fun j => 2 * ((a i * b i) * (a j * b j)))) =
                 sumInt n (fun i => 2 * sumInt n (fun j => (a i * b i) * (a j * b j))) := by
        apply sumInt_congr; intro i; exact sumInt_mul_left n 2 _
      rw [h2l, sumInt_mul_left]
      apply congrArg (2 * ·)
      have hi : sumInt n (fun i => sumInt n (fun j => (a i * b i) * (a j * b j))) =
                sumInt n (fun i => (a i * b i) * sumInt n (fun j => a j * b j)) := by
        apply sumInt_congr; intro i; exact sumInt_mul_left n _ _
      rw [hi]
      have hc : sumInt n (fun i => (a i * b i) * sumInt n (fun j => a j * b j)) =
                sumInt n (fun i => sumInt n (fun j => a j * b j) * (a i * b i)) := by
        apply sumInt_congr; intro i; exact Int.mul_comm _ _
      rw [hc, sumInt_mul_left, Int.mul_comm]
    rw [ht1, ht2, ht3]
    omega
  refine ⟨hlag, ?_⟩
  have hnn : 0 ≤ sumInt n (fun i => sumInt n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) := by
    apply sumInt_nonneg; intro i
    apply sumInt_nonneg; intro j
    by_cases h0 : 0 ≤ a i * b j - a j * b i
    · exact Int.mul_nonneg h0 h0
    · have hle : a i * b j - a j * b i ≤ 0 := by omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos hle hle
  omega
