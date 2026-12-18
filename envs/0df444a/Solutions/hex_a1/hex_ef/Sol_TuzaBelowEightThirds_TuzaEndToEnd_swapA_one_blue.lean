-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.swapA_one_blue
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:35.971625+00:00
-- url     : https://prove2.me/submissions/02b3134c-5f92-4f18-8889-f454297abcc0

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} {O A S : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A) (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hS : S ⊆ pairedRoots O A) :
    ∀ T ∈ swapA O A S, blueCount (swapO O A S) T = 1 := by
  intro T hT
  have hO_edges : packEdges (swapO O A S) =
      (packEdges O \ packEdges S) ∪ packEdges (S.image (outerPageOf O A)) := by
    rw [swapO, packEdges_union, hO.packEdges_sdiff (hS.trans (pairedRoots_subset O A))]
  rw [swapA, Finset.mem_union] at hT
  rcases hT with hTA | hTS
  · rw [Finset.mem_sdiff] at hTA
    have hT_disj_img : Disjoint (triEdges T) (packEdges (S.image (outerPageOf O A))) := by
      rw [Finset.disjoint_left]
      intro e heT heI
      obtain ⟨T', hT'I, heT'⟩ := mem_packEdges_iff.mp heI
      obtain ⟨R', hR'S, rfl⟩ := Finset.mem_image.mp hT'I
      have hEq := owner_eq_of_mem_triEdges hA hTA.1 (outerPageOf_mem (hS hR'S)) heT heT'
      exact hTA.2 (hEq ▸ hT'I)
    have hT_disj_S : Disjoint (triEdges T) (packEdges S) := by
      rw [Finset.disjoint_left]
      intro e heT heS
      obtain ⟨R', hR'S, heR'⟩ := mem_packEdges_iff.mp heS
      have hEq := outerPageOf_eq_of_mem hO hO_max hA hAb (pairedRoots_subset O A (hS hR'S))
        hTA.1 (fun hd => Finset.disjoint_left.mp hd heT heR')
      exact hTA.2 (hEq ▸ Finset.mem_image_of_mem (outerPageOf O A) hR'S)
    have hEq_inter : triEdges T ∩ packEdges (swapO O A S) = triEdges T ∩ packEdges O := by
      ext e
      rw [hO_edges]
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨heT, ⟨heO, _⟩ | heI⟩
        · exact ⟨heT, heO⟩
        · exact (Finset.disjoint_left.mp hT_disj_img heT heI).elim
      · rintro ⟨heT, heO⟩
        exact ⟨heT, Or.inl ⟨heO, fun heS => Finset.disjoint_left.mp hT_disj_S heT heS⟩⟩
    unfold blueCount
    rw [hEq_inter]
    exact hAb T hTA.1
  · -- T ∈ S: its only edge in packEdges (swapO O A S) is the spine of T and outerPageOf O A T.
    have hEq_inter : triEdges T ∩ packEdges (swapO O A S) = spineEdgeSet O A T := by
      ext e
      rw [hO_edges, spineEdgeSet]
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨heT, ⟨_, hnotS⟩ | heI⟩
        · exact (hnotS (mem_packEdges_iff.mpr ⟨T, hTS, heT⟩)).elim
        · obtain ⟨T', hT'I, heT'⟩ := mem_packEdges_iff.mp heI
          obtain ⟨R', hR'S, rfl⟩ := Finset.mem_image.mp hT'I
          have hEq : R' = T := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (outerPageOf_disjoint_other_root hO hAb (hS hR'S)
                (pairedRoots_subset O A (hS hTS)) (Ne.symm hne)) heT' heT
          exact ⟨heT, hEq ▸ heT'⟩
      · rintro ⟨heT, heAT⟩
        exact ⟨heT, Or.inr (mem_packEdges_iff.mpr ⟨_, Finset.mem_image_of_mem _ hTS, heAT⟩)⟩
    unfold blueCount
    rw [hEq_inter, spineEdgeSet_eq_singleton hO hA hAb (hS hTS), Finset.card_singleton]
