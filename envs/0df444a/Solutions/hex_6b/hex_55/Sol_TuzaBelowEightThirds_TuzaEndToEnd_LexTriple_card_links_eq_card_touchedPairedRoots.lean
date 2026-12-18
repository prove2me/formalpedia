-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.LexTriple.card_links_eq_card_touchedPairedRoots
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:06:20.778426+00:00
-- url     : https://prove2.me/submissions/dc94bf65-0e2d-43b2-8603-e82061f403b2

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
import Theorems.hex_10.hex_54.Thm_TuzaBelowEightThirds_TuzaEndToEnd_source_meets_at_most_one_paired_root
import Theorems.hex_63.hex_a2.Thm_TuzaBelowEightThirds_TuzaEndToEnd_each_paired_root_at_most_one_source

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section GeometryHelpers

variable {V : Type*} [DecidableEq V]


end GeometryHelpers


section RegionalBound

variable {V : Type*} [DecidableEq V]


end RegionalBound


section BoundaryGroups

variable {V : Type*} [DecidableEq V]


/-- Under `(k, a)`-maximality, the number of links equals the number of touched
paired roots. -/
theorem card_links_eq_card_touchedPairedRoots {G : SimpleGraph V}
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hA_max : ∀ O' A', IsTrianglePacking G O' → O'.card = O.card →
      IsTrianglePacking G A' → (∀ T ∈ A', blueCount O' T = 1) → A'.card ≤ A.card)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1) :
    (links O A Qs).card = (touchedPairedRoots O A Qs).card := by
  classical
  let pairedOf : Finset V → Finset V := fun q =>
    if h : ∃ R ∈ pairedRoots O A, ¬ Disjoint (triEdges q) (triEdges R) then Classical.choose h else ∅
  have hpairedOf : ∀ q ∈ links O A Qs,
      pairedOf q ∈ pairedRoots O A ∧ ¬ Disjoint (triEdges q) (triEdges (pairedOf q)) := by
    intro q hq
    have hex := (mem_links_iff.mp hq).2
    simpa only [pairedOf, hex, ↓reduceDIte] using Classical.choose_spec hex
  refine Finset.card_bij (fun q _ => pairedOf q) ?_ ?_ ?_
  · intro q hq
    have ⟨hRp, hm⟩ := hpairedOf q hq
    exact mem_touchedPairedRoots_iff.mpr ⟨hRp, q, (mem_links_iff.mp hq).1, hm⟩
  · intro q₁ h1 q₂ h2 hEq
    have ⟨hRp1, hm1⟩ := hpairedOf q₁ h1
    have ⟨_, hm2⟩ := hpairedOf q₂ h2
    exact each_paired_root_at_most_one_source hO hO_max hA hAb hA_max hQ hQr
      hRp1 (mem_links_iff.mp h1).1 (mem_links_iff.mp h2).1 hm1 (hEq ▸ hm2)
  · intro R hR
    have hRp : R ∈ pairedRoots O A := touchedPairedRoots_subset O A Qs hR
    obtain ⟨q, hqQs, hmqR⟩ := (mem_touchedPairedRoots_iff.mp hR).2
    have hqLink : q ∈ links O A Qs := mem_links_iff.mpr ⟨hqQs, R, hRp, hmqR⟩
    refine ⟨q, hqLink, ?_⟩
    have ⟨hR'p, hmqR'⟩ := hpairedOf q hqLink
    exact source_meets_at_most_one_paired_root hO hO_max hA hAb hQ hQr hqQs hR'p hRp hmqR' hmqR


end BoundaryGroups


section BoundaryDecomposition

variable {V : Type*} [DecidableEq V]


end BoundaryDecomposition

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} (lt : LexTriple G) :
    (links lt.O lt.A (Q lt.O lt.P)).card = (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card :=
  TuzaEndToEnd.card_links_eq_card_touchedPairedRoots lt.valid.O_pack
    (fun _ h => lt.card_le_O_card h) lt.valid.A_pack lt.valid.A_one_blue
    (fun _ _ h1 h2 h3 h4 => lt.max_A_of_O h1 h2 h3 h4)
    (lt.valid.P_pack.subset (Q_subset lt.O lt.P))
    (fun _ hq => (mem_Q_iff.mp hq).2)
