-- Prove2me | solution 1 for HsVirial.mem_nbcBaseSubsets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:17:22.47077+00:00
-- url     : https://prove2.me/submissions/bab6ad60-af1d-4908-9412-0d6d6798a02d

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
theorem _root_.solution {M : Matroid α} {A : Finset α}
    (hA : A ∈ nbcBaseSubsets M) :
    A ∈ spanningSubsets M ∧ ¬IsNBCBad M A := by
  classical
  exact Finset.mem_filter.mp hA
end HsVirial
