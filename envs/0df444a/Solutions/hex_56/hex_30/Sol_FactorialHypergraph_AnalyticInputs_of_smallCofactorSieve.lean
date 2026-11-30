-- Prove2me | solution 1 for FactorialHypergraph.AnalyticInputs.of_smallCofactorSieve
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:34:58.607489+00:00
-- url     : https://prove2.me/submissions/3b67d61e-bbb4-4dbb-af59-52006f16d1e6

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Theorems.hex_dc.hex_c1.Thm_FactorialHypergraph_largePrimeFactor_fortieth
import Theorems.hex_f1.hex_23.Thm_FactorialHypergraph_AnalyticInputs_of_two


set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
namespace AnalyticInputs
theorem _root_.solution
    (h3 : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ L₀ : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ L : ℕ, L₀ ≤ L →
        ((smallCofactorSet α L).card : ℝ)
          ≤ C₀ * (α * L + (L : ℝ) / Real.log L + (L : ℝ) ^ ((1 + α) / 2) * (Real.log L) ^ 2)) :
    AnalyticInputs :=
  AnalyticInputs.of_two largePrimeFactor_fortieth h3
end AnalyticInputs
end FactorialHypergraph
