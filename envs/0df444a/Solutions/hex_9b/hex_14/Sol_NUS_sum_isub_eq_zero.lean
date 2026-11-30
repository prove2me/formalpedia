-- Prove2me | solution 1 for NUS.sum_isub_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:07:11.183965+00:00
-- url     : https://prove2.me/submissions/6034d604-5852-4740-8c9b-227608d30b0d

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
namespace NUS
theorem _root_.solution {α : Type*} [DecidableEq α] (T : Finset α) {a b : α}
    (ha : a ∈ T) (hb : b ∈ T) : ∑ k ∈ T, isub a b k = 0 := by
  simp [isub, Finset.sum_sub_distrib, ha, hb]
end NUS
