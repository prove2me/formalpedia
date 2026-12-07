-- Prove2me | solution 2 for Scott1976.DataTypesAsLattices.mem_e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:22.518663+00:00
-- url     : https://prove2.me/submissions/8c22e6a8-f016-47c8-a173-39a8ac2cddcf

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice
import Definitions.hex_8e.hex_e6.Def_Scott1976_DataTypesAsLattices_Pomega
set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
theorem solution {n k : ℕ} : k ∈ e n ↔ n.testBit k := by 
  exact Iff.rfl
