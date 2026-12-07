-- Prove2me | solution 2 for Scott1976.DataTypesAsLattices.mem_graph
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:39:59.196041+00:00
-- url     : https://prove2.me/submissions/7339b2f8-b366-4291-ac54-7ebe7ab69318

import Definitions.hex_d5.hex_f7.Def_Scott1976_DataTypesAsLattices_Continuous
import Definitions.hex_bf.hex_ae.Def_Scott1976_DataTypesAsLattices_Graph
set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
theorem solution {f : Pomega → Pomega} {p : ℕ} :
    p ∈ graph f ↔ ∃ n m, p = pair n m ∧ m ∈ f (e n) := by 
  exact Iff.rfl
