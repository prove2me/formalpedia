-- Prove2me | solution 1 for PvsNP.SparseSyndromeWeights.weighted_subset_sum
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T17:52:50.876509+00:00
-- url     : https://prove2.me/submissions/d27e186c-f236-4602-a103-5e5f9c8a26bf

import Mathlib

namespace PvsNPSparseSyndromeWeights

variable {Index Scalar : Type*} [DecidableEq Index] [CommSemiring Scalar]

/-- Sum the product weights of the supersets of a fixed lower set. -/
theorem sum_interval_weights (weight : Index → Scalar) {lower upper : Finset Index}
    (inside : lower ⊆ upper) :
    (∑ term ∈ Finset.Icc lower upper, ∏ i ∈ term, weight i) =
      (∏ i ∈ lower, weight i) * ∏ i ∈ upper \ lower, (1 + weight i) := by
  rw [Finset.Icc_eq_image_powerset inside, Finset.sum_image]
  · rw [Finset.prod_one_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro free member
    have bounded := Finset.mem_powerset.mp member
    have separated : Disjoint lower free := by
      rw [Finset.disjoint_left]
      intro i fixed optional
      exact (Finset.mem_sdiff.mp (bounded optional)).2 fixed
    exact Finset.prod_union separated
  · intro first firstMem second secondMem equal
    have recover (free : Finset Index) (mem : free ∈ (upper \ lower).powerset) :
        (lower ∪ free) \ lower = free := by
      have bounded := Finset.mem_powerset.mp mem
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨either, absent⟩ => either.resolve_left absent,
        fun found => ⟨Or.inr found, (Finset.mem_sdiff.mp (bounded found)).2⟩⟩
    simpa only [recover first firstMem, recover second secondMem] using
      congrArg (fun term : Finset Index => term \ lower) equal

/-- The weighted Boolean subset transform can be accumulated directly from
the values, including when the output monomials must contain a fixed set. -/
theorem weighted_subset_sum (values : Finset Index → Scalar) (weight : Index → Scalar)
    {required upper : Finset Index} (valid : required ⊆ upper) :
    (∑ term ∈ Finset.Icc required upper,
      (∑ point ∈ term.powerset, values point) * ∏ i ∈ term, weight i) =
    ∑ point ∈ upper.powerset,
      values point * (∏ i ∈ point ∪ required, weight i) *
        ∏ i ∈ upper \ (point ∪ required), (1 + weight i) := by
  calc
    _ = ∑ term ∈ upper.powerset, ∑ point ∈ upper.powerset,
        if required ⊆ term ∧ point ⊆ term then values point * ∏ i ∈ term, weight i else 0 := by
      rw [Finset.Icc_eq_filter_powerset, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro term member
      by_cases contains : required ⊆ term
      · simp only [contains, if_true, true_and, Finset.sum_mul]
        rw [← Finset.sum_filter]
        congr 1
        ext point
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun bounded => ⟨bounded.trans (Finset.mem_powerset.mp member), bounded⟩, And.right⟩
      · simp [contains]
    _ = ∑ point ∈ upper.powerset, ∑ term ∈ upper.powerset,
        if required ⊆ term ∧ point ⊆ term then values point * ∏ i ∈ term, weight i else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro point member
      have condition (term : Finset Index) :
          (required ⊆ term ∧ point ⊆ term) ↔ point ∪ required ⊆ term := by
        rw [Finset.union_subset_iff, and_comm]
      simp_rw [condition]
      rw [← Finset.sum_filter, ← Finset.Icc_eq_filter_powerset, ← Finset.mul_sum,
        sum_interval_weights weight (Finset.union_subset (Finset.mem_powerset.mp member) valid),
        mul_assoc]

end PvsNPSparseSyndromeWeights


theorem solution {Index Scalar : Type*} [DecidableEq Index] [CommSemiring Scalar] (values : Finset Index → Scalar) (weight : Index → Scalar)
    {required upper : Finset Index} (valid : required ⊆ upper) :
    (∑ term ∈ Finset.Icc required upper,
      (∑ point ∈ term.powerset, values point) * ∏ i ∈ term, weight i) =
    ∑ point ∈ upper.powerset,
      values point * (∏ i ∈ point ∪ required, weight i) *
        ∏ i ∈ upper \ (point ∪ required), (1 + weight i) :=
  PvsNPSparseSyndromeWeights.weighted_subset_sum values weight valid
