-- Prove2me | solution 1 for FactorialHypergraph.largePrimeFactor_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:18:10.974948+00:00
-- url     : https://prove2.me/submissions/d3ccc692-1f74-4987-818a-45c19e10a481

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Theorems.hex_dc.hex_c1.Thm_FactorialHypergraph_largePrimeFactor_fortieth

set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSet N).card : ℝ) :=
  largePrimeFactor_fortieth
end FactorialHypergraph
