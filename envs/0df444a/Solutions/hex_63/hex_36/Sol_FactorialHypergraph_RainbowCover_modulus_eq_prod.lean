-- Prove2me | solution 1 for FactorialHypergraph.RainbowCover.modulus_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:40:15.642054+00:00
-- url     : https://prove2.me/submissions/e3569662-5f60-4679-9e54-a7150133bba0

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover

set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
open FactorialHypergraph.RainbowCover
namespace FactorialHypergraph.RainbowCover
theorem _root_.solution (C : RainbowCover L) : C.modulus = ∏ q ∈ C.Q, q := rfl
end FactorialHypergraph.RainbowCover
