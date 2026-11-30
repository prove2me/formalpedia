-- Prove2me | solution 1 for FactorialHypergraph.auxiliary_erdos_problem_of_sieve_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:42:43.08315+00:00
-- url     : https://prove2.me/submissions/be6f9684-5cb7-4fe0-ac40-9235bca873d5

import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Definitions.hex_20.hex_fb.Def_FactorialHypergraph_A3Main
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Definitions.hex_54.hex_55.Def_FactorialHypergraph_Assembly
import Theorems.hex_17.hex_66.Thm_FactorialHypergraph_AnalyticInputs_of_sieve_theorem
import Theorems.hex_1f.hex_c6.Thm_FactorialHypergraph_auxiliary_erdos_problem


set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution (hs : UpperBoundSieveDimOne) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ n : ℕ,
      L.factorial < n ∧
      n ≤ (L + 1).factorial ∧
      (∀ p : ℕ, p.Prime → p ∣ n → L < p) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ L → ¬ (n - k.factorial).Prime ∧ 1 < n - k.factorial :=
  auxiliary_erdos_problem (AnalyticInputs.of_sieve_theorem hs)
end FactorialHypergraph
