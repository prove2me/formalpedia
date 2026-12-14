-- Prove2me | solution 1 for sudoku16_xor_weight55_two_cell_trace_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T20:37:53.941121+00:00
-- url     : https://prove2.me/submissions/c3f44e16-276e-4239-afc4-23fb38b9f5ca
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_51.hex_5b.Def_sudoku16_xor_weight55_trace_cnf
import Theorems.hex_74.hex_20.Thm_sudoku16_xor_weight55_trace_cnf_unsat

open Xor84PublicCases.Sudoku81 Xor84PublicCases.Xor84Incidence Xor84PublicCases.Xor84ShortPanel
open Weight55CNF
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace TraceEncoding

private theorem pairList : ∀ p : Pair, p ∈ pairs := by decide
private theorem pairsNodup : pairs.Nodup := by decide

private theorem memSubsets {u : Finset Pair} {n : Nat} : u ∈ subsets n ↔ u.card = n := by
  constructor
  · rintro h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    obtain ⟨sub, len⟩ := List.mem_sublistsLen.mp hl
    exact (List.toFinset_card_of_nodup (sub.nodup pairsNodup)).trans len
  · intro h
    let l := pairs.filter fun j => decide (j ∈ u)
    have eq : l.toFinset = u := by ext j; simp [l, pairList]
    have sub : l.Sublist pairs := List.filter_sublist
    exact List.mem_map.mpr ⟨l, List.mem_sublistsLen.mpr ⟨sub, by
      rw [← List.toFinset_card_of_nodup (sub.nodup pairsNodup), eq, h]⟩, eq⟩

private def chosen (rows : Pair → Finset Pair) (p : Cell) : Bool :=
  decide (inner p ∈ rows (outer p))

private theorem geometricClauses (rows : Pair → Finset Pair)
    (capacity : ∀ k, (rows k).card ≤ cap k)
    (hits : ∀ e ∈ edges, ∃ p ∈ e, chosen rows p = true) :
    ∀ r ∈ clauses edges, ∃ p ∈ r.2, chosen rows p = r.1 := by
  intro r hr
  rcases List.mem_append.mp hr with pos | neg
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp pos
    exact hits e he
  · obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp neg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    suffices h : ¬ u ⊆ rows k by
      obtain ⟨j, inU, missing⟩ := Finset.not_subset.mp h
      exact ⟨slot true k j, Finset.mem_image.mpr ⟨j, inU, rfl⟩, by
        simpa [chosen, inner, outer, slot] using missing⟩
    intro sub
    rcases List.mem_append.mp hu with excess | forbidden
    · have := memSubsets.mp excess
      have := Finset.card_le_card sub
      have := capacity k
      omega
    · split at forbidden
      · simp at forbidden
      rename_i regular
      have small : (rows k).card ≤ 5 := by simpa [cap, not_or.mp regular] using capacity k
      obtain ⟨y, ry, card⟩ := Finset.exists_superset_card_eq small (by decide)
      have hy : y ∈ legalFive (internalEdges edges k) := by
        apply List.mem_filter.mpr
        refine ⟨memSubsets.mpr card, List.all_eq_true.mpr ?_⟩
        intro e he
        obtain ⟨support, hs, rfl⟩ := List.mem_map.mp he
        obtain ⟨hs, localOnly⟩ := List.mem_filter.mp hs
        obtain ⟨p, hp, onBoard⟩ := hits support hs
        have key : outer p = k := (of_decide_eq_true localOnly) p hp
        apply decide_eq_true
        refine ⟨inner p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ry ?_⟩
        simpa [chosen, key] using onBoard
      have invalid := (Bool.and_eq_true_iff.mp (List.mem_filter.mp forbidden).2).1
      have valid : (legalFive (internalEdges edges k)).any (fun y => decide (u ⊆ y)) = true :=
        List.any_eq_true.mpr ⟨y, hy, decide_eq_true (sub.trans ry)⟩
      simp [valid] at invalid

private def digit (n : Nat) : Q := ⟨n % 4, Nat.mod_lt _ (by decide)⟩
private def decode (n : Nat) : Cell := (digit (n/64), digit (n/16), digit (n/4), digit n)
private theorem decodeIdx : ∀ p : Cell, decode (idx p) = p := by decide

private theorem litIndex (b : Bool) (p : Cell) : literal (dimacsLit b p) = (idx p, b) := by
  cases b
  · change (((-((idx p : Int) + 1)).natAbs - 1, decide (0 < -((idx p : Int) + 1))) : Nat × Bool) = _
    rw [Int.natAbs_neg]
    simp [Int.natAbs_add_of_nonneg]
  · simp [literal, dimacsLit, Int.natAbs_add_of_nonneg]

private theorem uniqueSubset {x : List Int} {cs : List (List Int)} (hx : x ∈ unique cs) : x ∈ cs := by
  induction cs with
  | nil => simp [unique] at hx
  | cons a as ih =>
    simp only [unique] at hx
    split at hx
    · exact List.mem_cons_of_mem _ (ih hx)
    · rcases List.mem_cons.mp hx with h | h
      · exact List.mem_cons.mpr (.inl h)
      · exact List.mem_cons_of_mem _ (ih h)

private theorem model (rows : Pair → Finset Pair)
    (capacity : ∀ k, (rows k).card ≤ cap k)
    (anchored : ∀ j, j ∈ rows anchor ↔ canonical.testBit (pairIndex j) = true)
    (hits : ∀ e ∈ edges, ∃ p ∈ e, chosen rows p = true) :
    formula.Sat (fun i => chosen rows (decode i)) := by
  unfold Std.Sat.CNF.Sat Std.Sat.CNF.eval formula
  rw [List.all_toArray]
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
  obtain ⟨r, hr, packed⟩ := List.mem_filterMap.mp (List.mem_mergeSort.mp (uniqueSubset hl))
  obtain ⟨p, hp, selected⟩ := geometricClauses rows capacity hits r hr
  unfold pack at packed
  split at packed
  · cases packed
  rename_i unsolved
  obtain rfl := Option.some.inj packed
  have free : outer p ≠ anchor := by
    intro eq
    apply unsolved
    refine ⟨p, hp, eq, ?_⟩
    have consistent : chosen rows p = canonical.testBit (pairIndex (inner p)) := by
      apply Bool.eq_iff_iff.mpr
      simpa [chosen, eq] using anchored (inner p)
    exact consistent.symm.trans selected
  apply List.any_eq_true.mpr
  refine ⟨literal (dimacsLit r.1 p), List.mem_map.mpr ⟨_, (Finset.mem_sort _).mpr
    (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, free⟩, rfl⟩), rfl⟩, ?_⟩
  simp [litIndex, decodeIdx, selected]

theorem traceBound (unsat : formula.Unsat) :

    let heavy : Pair := (1, 1)
    let anchor : Pair := (0, 2)
    ∀ rows : Pair → Finset Pair,
      rows heavy = ∅ →
      (∀ k, k ≠ heavy → (rows k).card ≤ if k = (0, 0) then 6 else 5) →
      (∀ j, j ∈ rows anchor ↔ canonical.testBit (pairIndex j) = true) →
      ∀ holes : Q → Finset Pair,
        (∀ d, ∀ j ∈ holes d, xor4 j.1 j.2 = d) →
        (∀ d, ∀ m ∈ shortMasks, ∀ t : Cell,
          (∀ k, ∀ j ∈ rows k, m.testBit (idx (shift (slot true k j) t)) ≠ true) →
          let trace := Finset.univ.filter fun j : Pair =>
            m.testBit (idx (shift (slot true heavy j) t)) = true
          trace.card ≤ 2 → ¬ trace ⊆ holes d) →
        (∑ d : Q, (holes d).card) ≤ 7  := by
  intro h a rows empty capacity anchored holes fibers avoid
  change rows heavy = ∅ at empty
  change ∀ j, j ∈ rows anchor ↔ canonical.testBit (pairIndex j) = true at anchored
  let omitted := Finset.univ.biUnion holes
  have disjointFibers : (↑(Finset.univ : Finset Q) : Set Q).PairwiseDisjoint holes := by
    intro d _ e _ ne
    apply Finset.disjoint_left.mpr
    intro j hd he
    exact ne ((fibers d j hd).symm.trans (fibers e j he))
  have total : omitted.card = ∑ d : Q, (holes d).card := Finset.card_biUnion disjointFibers
  by_contra! tooMany
  let full (k : Pair) := if k = heavy then Finset.univ \ omitted else rows k
  have capFull (k : Pair) : (full k).card ≤ cap k := by
    by_cases hk : k = heavy
    · subst k
      have sz : (Finset.univ : Finset Pair).card = 16 := by decide
      simp only [full, if_pos rfl, cap, Finset.card_sdiff_of_subset (Finset.subset_univ _), sz, if_true]
      omega
    · simpa [full, cap, hk] using capacity k hk
  have capAnchor (j : Pair) : j ∈ full anchor ↔ canonical.testBit (pairIndex j) = true := by
    have ne : anchor ≠ heavy := by decide
    simpa [full, ne] using anchored j
  have hit (e : Finset Cell) (he : e ∈ edges) : ∃ p ∈ e, chosen full p = true := by
    obtain ⟨m, hm, he⟩ := List.mem_flatMap.mp (List.mem_dedup.mp he)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    obtain ⟨rank, d, same⟩ := of_decide_eq_true (List.mem_filter.mp ht).2
    by_contra! missed
    have missedOutside (k : Pair) (j : Pair) (hj : j ∈ rows k) :
        m.testBit (idx (shift (slot true k j) t)) ≠ true := by
      intro bit
      by_cases hk : k = heavy
      · simp [hk, empty] at hj
      · have no := missed (slot true k j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bit⟩)
        simp [chosen, inner, outer, slot, full, hk, hj] at no
    apply avoid d m hm t missedOutside rank
    intro j hj
    have member : slot true heavy j ∈ support m t :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    have missing := missed (slot true heavy j) member
    have inUnion : j ∈ omitted := by simpa [chosen, full, outer, inner, slot] using missing
    obtain ⟨other, _, ho⟩ := Finset.mem_biUnion.mp inUnion
    have eq : other = d := (fibers other j ho).symm.trans (same j hj)
    exact eq ▸ ho
  have sat := model full capFull capAnchor hit
  exact Bool.noConfusion (sat.symm.trans (unsat _))

end TraceEncoding

theorem solution :
    let heavy : Pair := (1, 1)
    let anchor : Pair := (0, 2)
    ∀ rows : Pair → Finset Pair,
      rows heavy = ∅ →
      (∀ k, k ≠ heavy → (rows k).card ≤ if k = (0, 0) then 6 else 5) →
      (∀ j, j ∈ rows anchor ↔ canonical.testBit (pairIndex j) = true) →
      ∀ holes : Q → Finset Pair,
        (∀ d, ∀ j ∈ holes d, xor4 j.1 j.2 = d) →
        (∀ d, ∀ m ∈ shortMasks, ∀ t : Cell,
          (∀ k, ∀ j ∈ rows k, m.testBit (idx (shift (slot true k j) t)) ≠ true) →
          let trace := Finset.univ.filter fun j : Pair =>
            m.testBit (idx (shift (slot true heavy j) t)) = true
          trace.card ≤ 2 → ¬ trace ⊆ holes d) →
        (∑ d : Q, (holes d).card) ≤ 7 := TraceEncoding.traceBound sudoku16_xor_weight55_trace_cnf_unsat
