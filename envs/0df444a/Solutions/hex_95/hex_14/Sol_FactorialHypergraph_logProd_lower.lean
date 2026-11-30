-- Prove2me | solution 1 for FactorialHypergraph.logProd_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:33:26.207307+00:00
-- url     : https://prove2.me/submissions/d042688a-ed5b-47e7-8b63-b77677fc62c1

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_98.hex_3f.Thm_FactorialHypergraph_mem_smoothSet
import Theorems.hex_ff.hex_00.Thm_FactorialHypergraph_sq_le_fq

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {N : ℕ} (hN : 2 ≤ N) (hlog : 0 < Real.log N) :
    ((smoothSet N).card : ℝ) * (2 * Real.log N - 2 * Real.log (Real.log N))
      ≤ ∑ i ∈ smoothSet N, Real.log (fq i) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℕ) < N := by omega
    exact_mod_cast this
  have hkey : ∀ i ∈ smoothSet N,
      2 * Real.log N - 2 * Real.log (Real.log N) ≤ Real.log (fq i) := by
    intro i hi
    obtain ⟨⟨hi1, hiN⟩, hlt, -⟩ := mem_smoothSet.mp hi
    have hdivpos : (0 : ℝ) < (N : ℝ) / Real.log N := div_pos hNpos hlog
    have hipos : (0 : ℝ) < (i : ℝ) := lt_trans hdivpos hlt
    have h1 : Real.log ((N : ℝ) / Real.log N) ≤ Real.log i :=
      Real.log_le_log hdivpos (le_of_lt hlt)
    have h2 : Real.log ((N : ℝ) / Real.log N) = Real.log N - Real.log (Real.log N) :=
      Real.log_div (ne_of_gt hNpos) (ne_of_gt hlog)
    have hsq : ((i : ℝ)) ^ 2 ≤ (fq i : ℝ) := by exact_mod_cast sq_le_fq i
    have h3 : Real.log ((i : ℝ) ^ 2) ≤ Real.log (fq i) :=
      Real.log_le_log (by positivity) hsq
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith
  calc ((smoothSet N).card : ℝ) * (2 * Real.log N - 2 * Real.log (Real.log N))
      = ∑ _i ∈ smoothSet N, (2 * Real.log N - 2 * Real.log (Real.log N)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ smoothSet N, Real.log (fq i) := Finset.sum_le_sum hkey
end FactorialHypergraph
