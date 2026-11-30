-- Prove2me | solution 1 for FactorialHypergraph.Palomar.quantitative_auxiliary_erdos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:50:50.82594+00:00
-- url     : https://prove2.me/submissions/2b6edd3a-f3d0-4b7e-9278-32bded94a175

import Definitions.hex_54.hex_55.Def_FactorialHypergraph_Assembly
import Definitions.hex_35.hex_b9.Def_FactorialHypergraph_Solution
import Theorems.hex_0d.hex_7d.Thm_FactorialHypergraph_main_quantitative_of_sieve_theorem


set_option autoImplicit true
open FactorialHypergraph FactorialHypergraph.Palomar
namespace FactorialHypergraph.Palomar
theorem _root_.solution (hs : UpperBoundSieveDimOne) :
    ∃ eta : ℝ, 0 < eta ∧ ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
      ((L + 1).factorial : ℝ) ^ eta / (100 * Real.log L)
        ≤ ((goodSet L).card : ℝ) := by
  exact main_quantitative_of_sieve_theorem hs
end FactorialHypergraph.Palomar
