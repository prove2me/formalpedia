-- Prove2me | solution 1 for HsVirial.leastNBCandidate_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:07.698129+00:00
-- url     : https://prove2.me/submissions/76bdf225-faf8-4db1-9ae6-7c9ec938b155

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
    (h : IsNBCBad M A) {e : α} (he : IsNBCandidate M A e) :
    leastNBCandidate M A h ≤ e := by
  apply Finset.min'_le
  exact (mem_nbcCandidates.mpr ⟨nbcCandidate_mem_ground he, he⟩)
end HsVirial
