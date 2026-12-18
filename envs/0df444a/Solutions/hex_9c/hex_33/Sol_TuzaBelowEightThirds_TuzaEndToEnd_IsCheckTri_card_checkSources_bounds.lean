-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.IsCheckTri.card_checkSources_bounds
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:03.546178+00:00
-- url     : https://prove2.me/submissions/dd5fee77-1315-4579-9e2b-438b537c7302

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
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J : Finset V} (hJ : IsCheckTri lt J) :
    1 ≤ (checkSources lt J).card ∧ (checkSources lt J).card ≤ 2 := by
  constructor
  · by_contra hlt
    have hemp : checkSources lt J = ∅ := Finset.card_eq_zero.mp (by omega)
    have hdisj : Disjoint (triEdges J) (packEdges (lt.Q \ ∅)) :=
      hemp ▸ disjoint_Q_sdiff_checkSources lt J
    obtain ⟨v0, _⟩ := Finset.card_pos.mp (by rw [hJ.1.card_eq]; omega : 0 < J.card)
    exact replacement_criterion_Q lt (Finset.empty_subset _) hJ.1 hJ.2.1 hdisj
      (x := fun _ => v0)
      (fun _ h => (Finset.notMem_empty _ h).elim)
      (by simp)
      (fun _ h => (Finset.notMem_empty _ h).elim)
  · -- Each source q ∈ checkSources lt J uses a distinct blue edge in sourceGates lt.O J
    have hex : ∀ q ∈ checkSources lt J, ∃ e ∈ sourceGates lt.O J, e ∈ triEdges q := by
      intro q hq
      rw [checkSources, Finset.mem_filter, Finset.not_disjoint_iff] at hq
      obtain ⟨e, heJ, heq⟩ := hq.2
      have heGate := hJ.inter_source_subset_gates hq.1 (Finset.mem_inter.mpr ⟨heJ, heq⟩)
      exact ⟨e, Finset.mem_inter.mpr ⟨heJ, (Finset.mem_inter.mp heGate).2⟩, heq⟩
    obtain ⟨e0, _⟩ := triEdges_nonempty_of_card_three hJ.1.card_eq
    classical
    let f : Finset V → Sym2 V := fun q =>
      if hq : q ∈ checkSources lt J then Classical.choose (hex q hq) else e0
    have hf_maps : Set.MapsTo f (checkSources lt J : Set (Finset V))
        (sourceGates lt.O J : Set (Sym2 V)) := by
      intro q hq
      have hq' : q ∈ checkSources lt J := Finset.mem_coe.mp hq
      rw [Finset.mem_coe]
      simp only [f, hq', ↓reduceDIte]
      exact (Classical.choose_spec (hex q hq')).1
    have hf_inj : Set.InjOn f (checkSources lt J : Set (Finset V)) := by
      intro q₁ h1 q₂ h2 hEq
      have h1' : q₁ ∈ checkSources lt J := Finset.mem_coe.mp h1
      have h2' : q₂ ∈ checkSources lt J := Finset.mem_coe.mp h2
      simp only [f, h1', h2', ↓reduceDIte] at hEq
      have hm1 := (Classical.choose_spec (hex q₁ h1')).2
      have hm2 := (Classical.choose_spec (hex q₂ h2')).2
      rw [hEq] at hm1
      exact owner_eq_of_mem_triEdges lt.Q_pack_G
        (checkSources_subset_Q lt J h1') (checkSources_subset_Q lt J h2') hm1 hm2
    have hle := Finset.card_le_card_of_injOn f hf_maps hf_inj
    rw [card_sourceGates hJ.1.card_eq hJ.2.1] at hle
    exact hle
