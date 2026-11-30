-- Prove2me | solution 1 for PvsNP.SparseRestrictionDifference.restriction_difference_and_degree
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T18:15:13.782636+00:00
-- url     : https://prove2.me/submissions/8145b8c1-b213-4c94-a94f-98d3d0cb74aa

import Mathlib

namespace PvsNPSparseRestrictionDifference

variable {Index Scalar : Type*} [DecidableEq Index] [CommRing Scalar]

/-- An indicator-assignment evaluation of a squarefree monomial. -/
def monomial (term point : Finset Index) : Scalar := if term ⊆ point then 1 else 0

private theorem monomial_union {term frozen point fixed : Finset Index}
    (apart : Disjoint point frozen) (within : fixed ⊆ frozen) :
    monomial (Scalar := Scalar) term (point ∪ fixed) =
      monomial (term ∩ frozen) fixed * monomial (term \ frozen) point := by
  have subsetSplit : term ⊆ point ∪ fixed ↔
      term ∩ frozen ⊆ fixed ∧ term \ frozen ⊆ point := by
    rw [Finset.disjoint_left] at apart
    constructor
    · intro subset
      constructor
      · intro i hi
        obtain ⟨inTerm, inFrozen⟩ := Finset.mem_inter.mp hi
        exact (Finset.mem_union.mp (subset inTerm)).resolve_left (fun known => apart known inFrozen)
      · intro i hi
        obtain ⟨inTerm, outside⟩ := Finset.mem_sdiff.mp hi
        exact (Finset.mem_union.mp (subset inTerm)).resolve_right (fun known => outside (within known))
    · rintro ⟨inside, outside⟩ i inTerm
      by_cases inFrozen : i ∈ frozen
      · exact Finset.mem_union.mpr (Or.inr (inside (Finset.mem_inter.mpr ⟨inTerm, inFrozen⟩)))
      · exact Finset.mem_union.mpr (Or.inl (outside (Finset.mem_sdiff.mpr ⟨inTerm, inFrozen⟩)))
  unfold monomial
  rw [if_congr subsetSplit rfl rfl]
  split_ifs <;> simp_all

/-- Differences between two settings of a low-coordinate block cancel
every monomial missing the block. The remaining terms lose relative degree. -/
theorem restriction_difference_and_degree
    (terms : Finset (Finset Index)) (coefficient : Finset Index → Scalar)
    (low frozen first second point : Finset Index) (degree : ℕ)
    (blockLow : frozen ⊆ low)
    (firstIn : first ⊆ frozen) (secondIn : second ⊆ frozen)
    (pointApart : Disjoint point frozen)
    (degreeBound : ∀ term ∈ terms, (term ∩ low).card ≤ degree + 1) :
    ((∑ term ∈ terms, coefficient term * monomial term (point ∪ first)) -
      (∑ term ∈ terms, coefficient term * monomial term (point ∪ second)) =
      ∑ term ∈ terms.filter (fun term => (term ∩ frozen).Nonempty),
        coefficient term * (monomial (term ∩ frozen) first - monomial (term ∩ frozen) second) *
          monomial (term \ frozen) point) ∧
    (∀ term ∈ terms.filter (fun term => (term ∩ frozen).Nonempty),
      ((term \ frozen) ∩ low).card ≤ degree) := by
  constructor
  · rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro term _
    rw [monomial_union pointApart firstIn, monomial_union pointApart secondIn]
    by_cases nonempty : (term ∩ frozen).Nonempty
    · simp only [if_pos nonempty]
      ring
    · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
      simp [empty, monomial]
  · intro term mem
    obtain ⟨termMem, shared⟩ := Finset.mem_filter.mp mem
    obtain ⟨i, inBoth⟩ := shared
    obtain ⟨inTerm, inBlock⟩ := Finset.mem_inter.mp inBoth
    have smaller : (term \ frozen) ∩ low ⊂ term ∩ low := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro j hj
        obtain ⟨outside, inLow⟩ := Finset.mem_inter.mp hj
        exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp outside).1, inLow⟩
      · intro same
        have visible : i ∈ (term \ frozen) ∩ low :=
          same.symm ▸ Finset.mem_inter.mpr ⟨inTerm, blockLow inBlock⟩
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp visible).1).2 inBlock
    exact Nat.lt_succ_iff.mp ((Finset.card_lt_card smaller).trans_le (degreeBound term termMem))

end PvsNPSparseRestrictionDifference


theorem solution {Index Scalar : Type*} [DecidableEq Index] [CommRing Scalar]
    (terms : Finset (Finset Index)) (coefficient : Finset Index → Scalar)
    (low frozen first second point : Finset Index) (degree : ℕ)
    (blockLow : frozen ⊆ low)
    (firstIn : first ⊆ frozen) (secondIn : second ⊆ frozen)
    (pointApart : Disjoint point frozen)
    (degreeBound : ∀ term ∈ terms, (term ∩ low).card ≤ degree + 1) :
    let monomial (term point : Finset Index) : Scalar := if term ⊆ point then 1 else 0
    ((∑ term ∈ terms, coefficient term * monomial term (point ∪ first)) -
      (∑ term ∈ terms, coefficient term * monomial term (point ∪ second)) =
      ∑ term ∈ terms.filter (fun term => (term ∩ frozen).Nonempty),
        coefficient term * (monomial (term ∩ frozen) first - monomial (term ∩ frozen) second) *
          monomial (term \ frozen) point) ∧
    (∀ term ∈ terms.filter (fun term => (term ∩ frozen).Nonempty),
      ((term \ frozen) ∩ low).card ≤ degree) := by
  exact PvsNPSparseRestrictionDifference.restriction_difference_and_degree terms coefficient
    low frozen first second point degree blockLow firstIn secondIn pointApart degreeBound
