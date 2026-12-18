-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.swap_preserves_H_tri
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:04:06.238083+00:00
-- url     : https://prove2.me/submissions/580d1db0-ffd3-4c68-aa87-1d5485e3fae2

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
    (hO : IsTrianglePacking G O) (hS : S ⊆ pairedRoots O A)
    {T : Finset V} (hTH : (G.deleteEdges (packEdges A : Set (Sym2 V))).IsNClique 3 T)
    (hdisjS : Disjoint (triEdges T) (packEdges S)) :
    (G.deleteEdges (packEdges (swapA O A S) : Set (Sym2 V))).IsNClique 3 T ∧
    triEdges T ∩ packEdges (swapO O A S) = triEdges T ∩ packEdges O ∧
    redCount (swapO O A S) T = redCount O T := by
  obtain ⟨hTG, hTA⟩ := isNClique_deleteEdges_iff.mp hTH
  have hTA' : Disjoint (triEdges T) (packEdges (swapA O A S)) := by
    rw [swapA, packEdges_union, Finset.disjoint_union_right]
    exact ⟨hTA.mono_right (packEdges_mono Finset.sdiff_subset), hdisjS⟩
  have himg_sub : S.image (outerPageOf O A) ⊆ A := fun X hX => by
    obtain ⟨R, hRS, rfl⟩ := Finset.mem_image.mp hX
    exact outerPageOf_mem (hS hRS)
  have hT_disj_img : Disjoint (triEdges T) (packEdges (S.image (outerPageOf O A))) :=
    hTA.mono_right (packEdges_mono himg_sub)
  have hO_edges : packEdges (swapO O A S) =
      (packEdges O \ packEdges S) ∪ packEdges (S.image (outerPageOf O A)) := by
    rw [swapO, packEdges_union, hO.packEdges_sdiff (hS.trans (pairedRoots_subset O A))]
  have hinter : triEdges T ∩ packEdges (swapO O A S) = triEdges T ∩ packEdges O := by
    ext e
    rw [hO_edges]
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨heT, ⟨heO, _⟩ | heI⟩
      · exact ⟨heT, heO⟩
      · exact (Finset.disjoint_left.mp hT_disj_img heT heI).elim
    · rintro ⟨heT, heO⟩
      exact ⟨heT, Or.inl ⟨heO, fun heS => Finset.disjoint_left.mp hdisjS heT heS⟩⟩
  have hred : redCount (swapO O A S) T = redCount O T := by
    have h1 := blueCount_add_redCount (O := swapO O A S) hTG.card_eq
    have h2 := blueCount_add_redCount (O := O) hTG.card_eq
    have hb : blueCount (swapO O A S) T = blueCount O T := by unfold blueCount; rw [hinter]
    omega
  exact ⟨isNClique_deleteEdges_iff.mpr ⟨hTG, hTA'⟩, hinter, hred⟩
