-- Prove2me | solution 1 for HsVirial.nbcBase_isBase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:49.271154+00:00
-- url     : https://prove2.me/submissions/8b39fe96-1e8e-4c6e-80c4-688432a64b29

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Theorems.hex_21.hex_45.Thm_HsVirial_spanning_not_nbcBad_isIndependent
import Theorems.hex_91.hex_ef.Thm_HsVirial_mem_nbcBaseSubsets

set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
namespace HsVirial
theorem _root_.solution {M : Matroid α} {A : Finset α}
    (hA : A ∈ nbcBaseSubsets M) : M.IsBase (A : Set α) := by
  have h := mem_nbcBaseSubsets hA
  exact (spanning_not_nbcBad_isIndependent h.1 h.2).isBase_of_spanning
    (mem_spanningSubsets h.1)
end HsVirial
