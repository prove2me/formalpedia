-- Prove2me | solution 1 for MindUpload.ClippedPeakCount.attainablePeakCount
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T12:16:24.722059+00:00
-- url     : https://prove2.me/submissions/d26596f7-05c7-4b99-be23-841495db2756

import Lean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter

open scoped BigOperators

/-- Choose values in a finite family of nonempty integer intervals, with
any prescribed sum between the sums of the endpoints. -/
private theorem fillClippedIntervals {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (lo hi : ι → ℕ) (n : ℕ)
    (h : ∀ i ∈ s, lo i ≤ hi i)
    (hl : (∑ i ∈ s, lo i) ≤ n) (hu : n ≤ ∑ i ∈ s, hi i) :
    ∃ x : ι → ℕ, (∀ i ∈ s, lo i ≤ x i ∧ x i ≤ hi i) ∧
      (∑ i ∈ s, x i) = n := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.sum_empty] at hu
    exact ⟨lo, by simp, by rw [Finset.sum_empty]; omega⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hl hu
    have ha' := h a (Finset.mem_insert_self _ _)
    have hs : ∀ i ∈ s, lo i ≤ hi i :=
      fun i hmem => h i (Finset.mem_insert_of_mem hmem)
    have hsum : (∑ i ∈ s, lo i) ≤ ∑ i ∈ s, hi i := Finset.sum_le_sum hs
    -- Supply just enough at a that the rest can still reach the total.
    let y := max (lo a) (n - ∑ i ∈ s, hi i)
    have hy : lo a ≤ y ∧ y ≤ hi a ∧ y ≤ n := by unfold y; omega
    obtain ⟨x, hx, hxn⟩ := ih (n - y) hs (by unfold y; omega) (by unfold y; omega)
    let z := fun i => if i = a then y else x i
    have hz (i) (hi : i ∈ s) : z i = x i :=
      if_neg (fun (e : i = a) => ha (e ▸ hi))
    refine ⟨z, ?_, ?_⟩
    · intro i hmem
      rcases Finset.mem_insert.mp hmem with rfl | his
      · simpa only [z, if_true] using And.intro hy.1 hy.2.1
      · rw [hz i his]
        exact hx i his
    · rw [Finset.sum_insert ha, Finset.sum_congr rfl hz, hxn]
      have hza : z a = y := if_pos rfl
      omega

theorem solution    {ι : Type*} [DecidableEq ι] (samples : Finset ι)
    (cap : ι → ℕ) (rail threshold total peaks : ℕ)
    (hrail : rail < threshold) :
    (∃ x : ι → ℕ, (∀ i ∈ samples, rail ≤ x i ∧ x i ≤ cap i) ∧
      (∑ i ∈ samples, x i) = total ∧
      (samples.filter (fun i => threshold ≤ x i)).card = peaks) ↔
    ∃ mask : Finset ι, mask ⊆ samples ∧ mask.card = peaks ∧
      (∀ i ∈ samples,
        (if i ∈ mask then threshold else rail) ≤
        (if i ∈ mask then cap i else min (cap i) (threshold - 1))) ∧
      (∑ i ∈ samples, if i ∈ mask then threshold else rail) ≤ total ∧
      total ≤ ∑ i ∈ samples, if i ∈ mask then cap i else min (cap i) (threshold - 1) := by
  constructor
  · rintro ⟨x, hx, hsum, hcard⟩
    let M := samples.filter (fun i => threshold ≤ x i)
    have bounds (i) (hi : i ∈ samples) :
        (if i ∈ M then threshold else rail) ≤ x i ∧
          x i ≤ (if i ∈ M then cap i else min (cap i) (threshold - 1)) := by
      have hxi := hx i hi
      simp only [M, Finset.mem_filter, hi, true_and]
      split <;> omega
    refine ⟨M, Finset.filter_subset _ _, hcard, ?_, ?_, ?_⟩
    · exact fun i hi => (bounds i hi).1.trans (bounds i hi).2
    · rw [← hsum]
      exact Finset.sum_le_sum fun i hi => (bounds i hi).1
    · rw [← hsum]
      exact Finset.sum_le_sum fun i hi => (bounds i hi).2
  · rintro ⟨M, hM, hcard, h, hl, hu⟩
    obtain ⟨x, hx, hsum⟩ := fillClippedIntervals samples
      (fun i => if i ∈ M then threshold else rail)
      (fun i => if i ∈ M then cap i else min (cap i) (threshold - 1))
      total h hl hu
    have hmask : samples.filter (fun i => threshold ≤ x i) = M := by
      ext i
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hp⟩
        by_contra hnot
        have hi' := (hx i hi).2
        rw [if_neg hnot] at hi'
        omega
      · intro hi
        have hi' := (hx i (hM hi)).1
        rw [if_pos hi] at hi'
        exact ⟨hM hi, hi'⟩
    refine ⟨x, ?_, hsum, hmask ▸ hcard⟩
    intro i hi
    have hxi := hx i hi
    split at hxi <;> omega
