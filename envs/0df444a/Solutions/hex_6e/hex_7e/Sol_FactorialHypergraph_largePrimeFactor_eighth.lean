-- Prove2me | solution 1 for FactorialHypergraph.largePrimeFactor_eighth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:17:20.854357+00:00
-- url     : https://prove2.me/submissions/f44da670-a210-4576-aa9b-1e53869626f9

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Theorems.hex_1a.hex_e0.Thm_FactorialHypergraph_largePrimeFactor_of_inputs_eight


set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution (h : LargePrimeInputs) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSetC 8 N).card : ℝ) :=
  largePrimeFactor_of_inputs_eight h
end FactorialHypergraph
