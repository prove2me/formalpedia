-- Prove2me | solution 1 for FactorialHypergraph.largePrimeFactor_of_pnt_psi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:15:17.108477+00:00
-- url     : https://prove2.me/submissions/5a09bb15-224f-470b-9d26-6b139b4ce958

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Theorems.hex_73.hex_4f.Thm_FactorialHypergraph_largePrimeFactor_of_inputs
import Theorems.hex_1b.hex_c4.Thm_FactorialHypergraph_largePrimeInputs_of_primeCountingUpper
import Theorems.hex_f1.hex_1b.Thm_FactorialHypergraph_primeCountingUpper_of_pnt_psi


set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution
    (h : Filter.Tendsto (fun x : ℝ => Chebyshev.psi x / x) Filter.atTop (nhds 1)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSet N).card : ℝ) :=
  largePrimeFactor_of_inputs
    (largePrimeInputs_of_primeCountingUpper (primeCountingUpper_of_pnt_psi h))
end FactorialHypergraph
