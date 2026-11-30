-- Prove2me | solution 1 for MarkovScattering.WordPlanarTrees.rootOrderSum_eq_amplitude
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:19:18.893305+00:00
-- url     : https://prove2.me/submissions/8a58fb93-c836-48ee-8e49-b2e20c28da2c

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Logic.Relation
import Definitions.hex_a3.hex_92.Def_MarkovScatteringPlanar_Components
import Definitions.hex_65.hex_11.Def_MarkovScatteringPlanar_GraphRecursion
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings
import Definitions.hex_27.hex_e1.Def_MarkovScatteringPlanar_Shuffle
import Definitions.hex_02.hex_fa.Def_MarkovScatteringPlanar_WordChain
import Definitions.hex_59.hex_ca.Def_MarkovScatteringPlanar_WordGeometry
import Definitions.hex_45.hex_af.Def_MarkovScatteringPlanar_WordPlanarTrees
import Theorems.hex_62.hex_15.Thm_MarkovScattering_WordPlanarTrees_orderSum_eq_branchSum
import Theorems.hex_a8.hex_9b.Thm_MarkovScattering_orderSum_union_of_separated

open scoped BigOperators

namespace MarkovScattering.WordPlanarTrees

open WordGeometry

variable {m : ℕ}

private theorem sum_trees_split {K : Type*} [Field K] (f : Tree m → K)
    (S : Finset (Fin m)) (hS : S.Nonempty) :
    (∑ T ∈ trees S, f T) =
      ∑ a ∈ S, ∑ L ∈ trees (left S a), ∑ R ∈ trees (right S a), f (.node a L R) := by
  rw [trees, if_pos hS, Finset.sum_biUnion]
  · simp only [Finset.sum_map, Finset.sum_product, nodeAt]
    exact Finset.sum_attach S (fun a => ∑ L ∈ trees (left S a),
      ∑ R ∈ trees (right S a), f (.node a L R))
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro T hT hT'
    obtain ⟨⟨L, R⟩, _, rfl⟩ := Finset.mem_map.mp hT
    obtain ⟨⟨L', R'⟩, _, h⟩ := Finset.mem_map.mp hT'
    change Tree.node b.val L' R' = Tree.node a.val L R at h
    exact hab (Subtype.ext (Tree.node.inj h).1.symm)

section Sum

variable {K : Type*} [Field K]

@[simp] private theorem trees_empty : trees (∅ : Finset (Fin m)) = {Tree.tip} := by
  rw [trees]
  simp

@[simp] private theorem amplitude_empty (D : Finset (Fin m) → K) : amplitude D ∅ = 1 := by
  simp [amplitude, diagramWeight]

private theorem amplitude_split (D : Finset (Fin m) → K) (S : Finset (Fin m)) (hS : S.Nonempty) :
    amplitude D S = ∑ a ∈ S, branchSum D (left S a) * branchSum D (right S a) := by
  unfold amplitude branchSum
  rw [sum_trees_split _ S hS]
  apply Finset.sum_congr rfl
  intro a _
  simp only [diagramWeight]
  symm
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

end Sum

end MarkovScattering.WordPlanarTrees

set_option autoImplicit false

open MarkovScattering
open scoped BigOperators
open MarkovScattering.WordPlanarTrees
open WordGeometry
variable {m : ℕ}
variable {K : Type*} [Field K]
theorem solution (D : Finset (Fin m) → K) (S : Finset (Fin m))
    (hi : Interval S) (hadd : AdditiveOn (lineGraph m) D S)
    (hnz : ∀ ⦃T : Finset (Fin m)⦄, T ⊂ S → T.Nonempty → D T ≠ 0) :
    rootOrderSum D S = amplitude D S := by
  by_cases hS : S.Nonempty
  · rw [rootOrderSum_delete D S hS, amplitude_split D S hS]
    apply Finset.sum_congr rfl
    intro a ha
    have hsub : left S a ∪ right S a ⊂ S := by
      rw [← erase_eq_split S a]
      exact Finset.erase_ssubset ha
    have hnzSplit : NonzeroOn D (left S a ∪ right S a) :=
      fun _ hT => hnz (Finset.ssubset_of_subset_of_ssubset hT hsub)
    rw [erase_eq_split S a, orderSum_union_of_separated _ _ (split_separated S a)
      (hadd.mono hsub.1) hnzSplit]
    rw [orderSum_eq_branchSum D (left S a) (hi.left a)
      (hadd.mono (left_ssubset ha).1) (hnzSplit.mono Finset.subset_union_left)]
    rw [orderSum_eq_branchSum D (right S a) (hi.right a)
      (hadd.mono (right_ssubset ha).1) (hnzSplit.mono Finset.subset_union_right)]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [rootOrderSum, orders, List.permutations_nil, orderWeight]
