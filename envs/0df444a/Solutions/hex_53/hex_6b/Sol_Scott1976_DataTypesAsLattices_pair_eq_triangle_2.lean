-- Prove2me | solution 2 for Scott1976.DataTypesAsLattices.pair_eq_triangle
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:13.762489+00:00
-- url     : https://prove2.me/submissions/55356f1a-5f75-4b9a-bb1a-44dda1b2dc9a

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice
import Definitions.hex_8e.hex_e6.Def_Scott1976_DataTypesAsLattices_Pomega
set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
theorem solution (n m : ℕ) : pair n m = triangle (n + m) + m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
