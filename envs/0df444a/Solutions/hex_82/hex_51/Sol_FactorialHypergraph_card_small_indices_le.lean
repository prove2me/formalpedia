-- Prove2me | solution 1 for FactorialHypergraph.card_small_indices_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:33:35.133383+00:00
-- url     : https://prove2.me/submissions/0e1642f3-4ef1-428f-a9c0-7f1844c4f4f1

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors

set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution {N : ℕ} (hlog : 100 ≤ Real.log N) :
    (((Finset.Icc 1 N).filter (fun i : ℕ => ¬ ((N : ℝ) / Real.log N < (i : ℝ)))).card : ℝ)
      ≤ 0.01 * (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hlog; simp at hlog; linarith
    · exact_mod_cast h
  have hlogpos : (0 : ℝ) < Real.log N := by linarith
  have hqpos : (0 : ℝ) ≤ (N : ℝ) / Real.log N := by positivity
  set K : ℕ := ⌊(N : ℝ) / Real.log N⌋₊ with hK
  have hsub : ((Finset.Icc 1 N).filter (fun i : ℕ => ¬ ((N : ℝ) / Real.log N < (i : ℝ))))
      ⊆ (Finset.Icc 1 K : Finset ℕ) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc, not_lt] at hi
    exact Finset.mem_Icc.mpr ⟨hi.1.1, Nat.le_floor hi.2⟩
  have hcard : (((Finset.Icc 1 N).filter
      (fun i : ℕ => ¬ ((N : ℝ) / Real.log N < (i : ℝ)))).card : ℝ) ≤ (K : ℝ) := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : ((Finset.Icc 1 N).filter
        (fun i : ℕ => ¬ ((N : ℝ) / Real.log N < (i : ℝ)))).card ≤ K := by omega
    exact_mod_cast h2
  have hfloor : (K : ℝ) ≤ (N : ℝ) / Real.log N := Nat.floor_le hqpos
  have hdiv : (N : ℝ) / Real.log N ≤ 0.01 * (N : ℝ) := by
    rw [div_le_iff₀ hlogpos]
    nlinarith
  linarith
end FactorialHypergraph
