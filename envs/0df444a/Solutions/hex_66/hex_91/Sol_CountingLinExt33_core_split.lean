-- Prove2me | solution 1 for CountingLinExt33.core_split
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T07:01:55.742133+00:00
-- url     : https://prove2.me/submissions/a7c28fea-ed0d-4107-b861-20334b93e4eb

import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main
open CountingLinExt33

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : IsMaximumAntichain P B) :
    lowerCore P B ∪ upperCore P B = core B ∧ Disjoint (lowerCore P B) (upperCore P B) := by
  classical
  let : PartialOrder (Fin n) := P
  have hl (x : Fin n) : x ∈ lowerCore P B ↔ x ∈ core B ∧ ∃ b ∈ B, P.lt x b := by
    simp only [lowerCore, Finset.mem_biUnion, predecessors, Finset.mem_filter]
    aesop
  have hu (x : Fin n) : x ∈ upperCore P B ↔ x ∈ core B ∧ ∃ b ∈ B, P.lt b x := by
    simp only [upperCore, Finset.mem_biUnion, successors, Finset.mem_filter]
    aesop
  constructor
  · ext x
    simp only [Finset.mem_union, hl, hu]
    refine ⟨fun h => h.elim And.left And.left, fun hx => ?_⟩
    by_contra! h
    have hxB : x ∉ B := (Finset.mem_sdiff.1 hx).2
    have ha : Antichain P (insert x B) := by
      intro u hmemu v hmemv huv
      rcases Finset.mem_insert.1 hmemu with rfl | huB
      · rcases Finset.mem_insert.1 hmemv with rfl | hvB
        · exact lt_irrefl _ huv
        · exact h.1 hx v hvB huv
      · rcases Finset.mem_insert.1 hmemv with rfl | hvB
        · exact h.2 hx u huB huv
        · exact hB.1 u huB v hvB huv
    have hv : (insert x B).card ≤ width P := by
      unfold width
      apply Finset.le_sup (f := Finset.card)
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ha⟩
    rw [Finset.card_insert_of_notMem hxB, hB.2] at hv
    omega
  · rw [Finset.disjoint_left]
    intro x hxl hxu
    obtain ⟨_, b, hb, hxb⟩ := (hl x).1 hxl
    obtain ⟨_, a, ha, hax⟩ := (hu x).1 hxu
    exact hB.1 a ha b hb (lt_trans hax hxb)
