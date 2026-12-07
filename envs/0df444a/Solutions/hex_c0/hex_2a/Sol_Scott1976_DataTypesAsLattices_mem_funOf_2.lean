-- Prove2me | solution 2 for Scott1976.DataTypesAsLattices.mem_funOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:48.363063+00:00
-- url     : https://prove2.me/submissions/98cf6c88-01ca-4b89-b4bf-3f8acf464ce9

import Definitions.hex_d5.hex_f7.Def_Scott1976_DataTypesAsLattices_Continuous
import Definitions.hex_bf.hex_ae.Def_Scott1976_DataTypesAsLattices_Graph
set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
theorem solution {u x : Pomega} {m : ℕ} :
    m ∈ funOf u x ↔ ∃ n, e n ⊆ x ∧ pair n m ∈ u := by 
  exact Iff.rfl
