-- Prove2me | solution 2 for FactorialHypergraph.RainbowCover.modulus_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:11.071915+00:00
-- url     : https://prove2.me/submissions/6c86f6c1-2b4f-45fb-af3f-b58edeffa94f

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
open FactorialHypergraph.RainbowCover
theorem solution (C : RainbowCover L) : C.modulus = ∏ q ∈ C.Q, q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
