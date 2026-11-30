-- Prove2me | solution 1 for FactorialHypergraph.upperBoundSieveDimOne_iff_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:24:31.794138+00:00
-- url     : https://prove2.me/submissions/af80419c-ee1a-454e-93c9-94a9b7e39f76

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
import Theorems.hex_9b.hex_ef.Thm_FactorialHypergraph_dim_anchored_of_interval

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution :
    UpperBoundSieveDimOne ↔ UpperBoundSieveDimOneInterval := by
  classical
  constructor
  · intro h C₁ k ε hC₁ hk hε hε1
    obtain ⟨C, hC, hmain⟩ := h C₁ k ε hC₁ hk hε hε1
    refine ⟨C, hC, ?_⟩
    intro A a P rho X z D hApos ha0 hasupp hX hPp hPz hz hr0 hrk hrε hrmul hI hD
    refine hmain A a P rho X z D hApos ha0 hasupp hX hPp hPz hz hr0 hrk hrε hrmul ?_ hI hD
    refine dim_anchored_of_interval hPp (fun ℓ hl => ?_) hI
    have := hrε ℓ hl
    linarith
  · intro h C₁ k ε hC₁ hk hε hε1
    obtain ⟨C, hC, hmain⟩ := h C₁ k ε hC₁ hk hε hε1
    refine ⟨C, hC, ?_⟩
    intro A a P rho X z D hApos ha0 hasupp hX hPp hPz hz hr0 hrk hrε hrmul _hA hI hD
    exact hmain A a P rho X z D hApos ha0 hasupp hX hPp hPz hz hr0 hrk hrε hrmul hI hD
end FactorialHypergraph
