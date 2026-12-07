-- Prove2me | solution 2 for Scott1976.DataTypesAsLattices.mem_ofNat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:37:48.850528+00:00
-- url     : https://prove2.me/submissions/49b06ec3-98cb-44cb-8968-fd3beb2ab01f

import Definitions.hex_04.hex_c9.Def_Scott1976_DataTypesAsLattices_Embedding
import Definitions.hex_1e.hex_a3.Def_Scott1976_DataTypesAsLattices_Lambda
set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
theorem solution {n k : ℕ} : k ∈ ofNat n ↔ k = n := by 
  exact Iff.rfl
