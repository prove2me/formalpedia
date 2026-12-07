-- Prove2me | solution 2 for HsVirial.matroidParitySign_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:00.758167+00:00
-- url     : https://prove2.me/submissions/77550ca2-dd33-4dca-973e-fbd3d27b4ce6

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid
set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
theorem solution (n : Nat) :
    matroidParitySign (n + 1) = -matroidParitySign n := by 
  rfl
