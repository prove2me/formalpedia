-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.swapO_card
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:59.672135+00:00
-- url     : https://prove2.me/submissions/b65936bd-8d3c-45a8-b785-477d0618d620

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
    (hO : IsTrianglePacking G O) (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hS : S ⊆ pairedRoots O A) :
    (swapO O A S).card = O.card := by
  have hSO : S ⊆ O := hS.trans (pairedRoots_subset O A)
  have hdisj : Disjoint (O \ S) (S.image (outerPageOf O A)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨R, hRS, rfl⟩ := Finset.mem_image.mp hT2
    have h1 := hAb (outerPageOf O A R) (outerPageOf_mem (hS hRS))
    have h3 := blueCount_of_mem (hO.1 _ (Finset.mem_sdiff.mp hT1).1).card_eq
      (Finset.mem_sdiff.mp hT1).1
    omega
  have himg_card : (S.image (outerPageOf O A)).card = S.card :=
    Finset.card_image_of_injOn (fun R₁ h1 R₂ h2 hEq => outerPageOf_inj hO hAb (hS h1) (hS h2) hEq)
  have hle : S.card ≤ O.card := Finset.card_le_card hSO
  rw [swapO, Finset.card_union_of_disjoint hdisj, himg_card, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hSO]
  omega
