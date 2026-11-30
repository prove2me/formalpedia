-- Prove2me | solution 1 for FactorialHypergraph.cover_cost_of_sieve_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:42:40.577327+00:00
-- url     : https://prove2.me/submissions/ac8ff503-8800-4e79-abc9-5161b0b359a4

import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Definitions.hex_20.hex_fb.Def_FactorialHypergraph_A3Main
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Definitions.hex_54.hex_55.Def_FactorialHypergraph_Assembly
import Theorems.hex_17.hex_66.Thm_FactorialHypergraph_AnalyticInputs_of_sieve_theorem
import Theorems.hex_7e.hex_e1.Thm_FactorialHypergraph_cover_cost


set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution (hs : UpperBoundSieveDimOne) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → kappa L ≤ (1 - δ) * L * Real.log L :=
  cover_cost (AnalyticInputs.of_sieve_theorem hs)
end FactorialHypergraph
