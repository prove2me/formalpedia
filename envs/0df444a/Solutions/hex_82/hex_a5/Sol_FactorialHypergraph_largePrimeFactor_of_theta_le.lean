-- Prove2me | solution 1 for FactorialHypergraph.largePrimeFactor_of_theta_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:16:24.024805+00:00
-- url     : https://prove2.me/submissions/30cec1f8-68f6-4aa1-a4ad-b43ad609e816

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Theorems.hex_73.hex_4f.Thm_FactorialHypergraph_largePrimeFactor_of_inputs
import Theorems.hex_1b.hex_c4.Thm_FactorialHypergraph_largePrimeInputs_of_primeCountingUpper
import Theorems.hex_cd.hex_d7.Thm_FactorialHypergraph_primeCountingUpper_of_theta_le


set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution {c : ℝ} (hc : c < 1.02)
    (hθ : ∀ᶠ x : ℝ in Filter.atTop, Chebyshev.theta x ≤ c * x) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSet N).card : ℝ) :=
  largePrimeFactor_of_inputs
    (largePrimeInputs_of_primeCountingUpper (primeCountingUpper_of_theta_le hc hθ))
end FactorialHypergraph
