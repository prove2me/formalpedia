-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise417.lfpSet_eq_closure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:32:19.717293+00:00
-- url     : https://prove2.me/submissions/c2783ee6-e9a1-491b-8b50-497d6a37121c

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Definitions.hex_85.hex_e6.Def_Scott1980_Neighborhood_Exercise417
import Theorems.hex_71.hex_47.Thm_Scott1980_Neighborhood_Exercise417_a_mem_F
import Theorems.hex_c7.hex_b2.Thm_Scott1980_Neighborhood_Exercise417_b_mem_F
import Theorems.hex_a4.hex_71.Thm_Scott1980_Neighborhood_Exercise417_leastSolution_eq
import Theorems.hex_57.hex_d0.Thm_Scott1980_Neighborhood_Exercise414_lfpSet_subset


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise417
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
namespace Scott1980.Neighborhood.Exercise417
theorem _root_.solution (a b : S) :
    lfpSet (F a b) = (Submonoid.closure ({a, b} : Set S) : Set S) := by
  apply Set.Subset.antisymm
  · -- `lfpSet ⊆ closure`: the closure is a (pre-)fixed point of `F`.
    have hclosed : F a b (Submonoid.closure ({a, b} : Set S)) ⊆
        (Submonoid.closure ({a, b} : Set S) : Set S) := by
      apply Set.union_subset
      · apply Set.union_subset
        · rintro s rfl; exact (Submonoid.closure ({a, b} : Set S)).one_mem
        · intro s hs
          rcases hs with rfl | rfl
          · exact Submonoid.subset_closure (Set.mem_insert _ _)
          · exact Submonoid.subset_closure (Set.mem_insert_of_mem _ rfl)
      · rintro s ⟨t, ht, u, hu, rfl⟩
        exact (Submonoid.closure ({a, b} : Set S)).mul_mem ht hu
    exact lfpSet_subset (F a b) hclosed
  · -- `closure ⊆ lfpSet`: `lfpSet` is a submonoid containing `{a, b}`.
    have hfix : F a b (lfpSet (F a b)) ⊆ lfpSet (F a b) :=
      le_of_eq (leastSolution_eq a b)
    have ha : a ∈ lfpSet (F a b) := hfix (a_mem_F a b _)
    have hb : b ∈ lfpSet (F a b) := hfix (b_mem_F a b _)
    have hmem : ({a, b} : Set S) ⊆ lfpSet (F a b) := by
      intro s hs
      rcases Set.mem_insert_iff.mp hs with h | h
      · rw [h]; exact ha
      · rw [Set.mem_singleton_iff.mp h]; exact hb
    exact (Submonoid.closure_le (S := preFixSubmonoid a b hfix)).mpr hmem
end Scott1980.Neighborhood.Exercise417
