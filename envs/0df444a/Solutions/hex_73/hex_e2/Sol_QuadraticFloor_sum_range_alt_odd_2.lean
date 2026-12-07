-- Prove2me | solution 2 for QuadraticFloor.sum_range_alt_odd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:19:11.157389+00:00
-- url     : https://prove2.me/submissions/946a5726-9be7-48b3-a1ee-b3be4bb73699

module
public import Definitions.hex_41.hex_98.Def_QuadraticFloor_Defs
public import Definitions.hex_11.hex_b6.Def_QuadraticFloor_RootCount
set_option autoImplicit true
@[expose] public section
public section
open QuadraticFloor
open Finset
theorem solution (m : ℕ) : ∑ r ∈ range (2 * m + 1), (-1 : ℤ) ^ r = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
