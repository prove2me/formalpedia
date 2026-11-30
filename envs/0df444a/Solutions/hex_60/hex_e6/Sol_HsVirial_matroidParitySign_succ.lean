-- Prove2me | solution 1 for HsVirial.matroidParitySign_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:16:57.034143+00:00
-- url     : https://prove2.me/submissions/eff9db1f-133e-4231-a4d4-fa643dc0d429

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
namespace HsVirial
theorem _root_.solution (n : Nat) :
    matroidParitySign (n + 1) = -matroidParitySign n := by
  rfl
end HsVirial
