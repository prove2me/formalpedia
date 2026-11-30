-- Prove2me | solution 1 for FactorialHypergraph.RainbowCover.log_modulus_eq_weight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:47:52.33828+00:00
-- url     : https://prove2.me/submissions/4de107f6-932d-4c48-8fb1-b1e673198b02

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Theorems.hex_63.hex_36.Thm_FactorialHypergraph_RainbowCover_modulus_eq_prod

set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
open FactorialHypergraph.RainbowCover
namespace FactorialHypergraph.RainbowCover
theorem _root_.solution (C : RainbowCover L) :
    Real.log (C.modulus : ℝ) = C.weight := by
  rw [modulus_eq_prod, weight]
  push_cast
  exact Real.log_prod (fun q hq => by
    exact_mod_cast Nat.cast_ne_zero.mpr (C.prime_mem q hq).pos.ne')
end FactorialHypergraph.RainbowCover
