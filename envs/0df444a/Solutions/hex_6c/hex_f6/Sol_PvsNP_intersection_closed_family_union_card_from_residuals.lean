-- Prove2me | solution 1 for PvsNP.intersection_closed_family_union_card_from_residuals
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T22:00:31.408195+00:00
-- url     : https://prove2.me/submissions/af131236-417d-4d2e-8440-eaec691edd52

import Mathlib

open scoped BigOperators

set_option autoImplicit false

open scoped BigOperators


namespace PvsNP.IntersectionClosedCoverage

variable {Point : Type*} [DecidableEq Point]

/-- The points whose smallest containing member of the family is a. -/
def part (family : Finset (Finset Point)) (a : Finset Point) : Finset Point :=
  a.filter (fun x => ∀ b ∈ family, x ∈ b → a ⊆ b)

variable (family : Finset (Finset Point))

theorem exists_smallest_part
    (closed : ∀ a ∈ family, ∀ b ∈ family, a ∩ b ∈ family)
    {x : Point} (covered : ∃ a ∈ family, x ∈ a) :
    ∃ a ∈ family, x ∈ part family a := by
  classical
  let containing := family.filter (fun a => x ∈ a)
  have nonempty : containing.Nonempty := by
    obtain ⟨a, ha, hx⟩ := covered
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hx⟩⟩
  obtain ⟨a, ha, minimal⟩ := Finset.exists_min_image containing Finset.card nonempty
  obtain ⟨inFamily, hasPoint⟩ := Finset.mem_filter.mp ha
  refine ⟨a, inFamily, Finset.mem_filter.mpr ⟨hasPoint, ?_⟩⟩
  intro b hb hx
  have intersect : a ∩ b ∈ containing :=
    Finset.mem_filter.mpr ⟨closed a inFamily b hb, Finset.mem_inter.mpr ⟨hasPoint, hx⟩⟩
  have eq : a ∩ b = a :=
    Finset.eq_of_subset_of_card_le (Finset.inter_subset_left) (minimal (a ∩ b) intersect)
  rw [← eq]
  exact Finset.inter_subset_right

theorem parts_pairwise_disjoint :
    (↑family : Set (Finset Point)).PairwiseDisjoint (part family) := by
  intro a ha b hb different
  refine Finset.disjoint_left.mpr ?_
  intro x xa xb
  have left := Finset.mem_filter.mp xa
  have right := Finset.mem_filter.mp xb
  exact different (Finset.Subset.antisymm (left.2 b hb right.1) (right.2 a ha left.1))

theorem region_card (closed : ∀ a ∈ family, ∀ b ∈ family, a ∩ b ∈ family)
    (a : Finset Point) (ha : a ∈ family) :
    a.card = ∑ b ∈ family.filter (· ⊆ a), (part family b).card := by
  classical
  let below := family.filter (· ⊆ a)
  have partition : a = below.biUnion (part family) := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb, partMem⟩ := exists_smallest_part family closed ⟨a, ha, hx⟩
      have inside := (Finset.mem_filter.mp partMem).2 a ha hx
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, inside⟩, partMem⟩
    · intro hx
      obtain ⟨b, hb, partMem⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp partMem).1
  have disjoint : (↑below : Set (Finset Point)).PairwiseDisjoint (part family) := by
    intro b hb c hc diff
    exact parts_pairwise_disjoint family (Finset.filter_subset _ _ hb)
      (Finset.filter_subset _ _ hc) diff
  change a.card = ∑ b ∈ below, (part family b).card
  rw [partition, Finset.card_biUnion disjoint]

theorem union_card (closed : ∀ a ∈ family, ∀ b ∈ family, a ∩ b ∈ family) :
    (family.biUnion id).card = ∑ a ∈ family, (part family a).card := by
  classical
  have partition : family.biUnion id = family.biUnion (part family) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, inside⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr (exists_smallest_part family closed ⟨a, ha, inside⟩)
    · intro hx
      obtain ⟨a, ha, inside⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨a, ha, (Finset.mem_filter.mp inside).1⟩
  rw [partition, Finset.card_biUnion (parts_pairwise_disjoint family)]

/-- A short explicit meet-closed family permits exact union cardinality
from the individual region cardinalities, even with large overlaps. -/
theorem union_card_from_residuals
    (closed : ∀ a ∈ family, ∀ b ∈ family, a ∩ b ∈ family)
    (residual : Finset Point → ℤ)
    (recurrence : ∀ a ∈ family,
      (a.card : ℤ) = residual a + ∑ b ∈ family.filter (· ⊂ a), residual b) :
    ((family.biUnion id).card : ℤ) = ∑ a ∈ family, residual a := by
  classical
  have unique (a : Finset Point) (ha : a ∈ family) : residual a = (part family a).card := by
    induction a using Finset.strongInductionOn with
    | _ a ih =>
      let below := family.filter (· ⊆ a)
      let proper := family.filter (· ⊂ a)
      have memBelow : a ∈ below := Finset.mem_filter.mpr ⟨ha, subset_rfl⟩
      have eraseBelow : below.erase a = proper := by
        ext b
        simp only [below, proper, Finset.mem_erase, Finset.mem_filter,
          Finset.ssubset_iff_subset_ne]
        tauto
      have cardEq : (a.card : ℤ) = ∑ b ∈ below, ((part family b).card : ℤ) := by
        exact_mod_cast region_card family closed a ha
      rw [← Finset.sum_erase_add below _ memBelow, eraseBelow, add_comm] at cardEq
      have sumEq : (∑ b ∈ proper, residual b) = ∑ b ∈ proper, ((part family b).card : ℤ) := by
        apply Finset.sum_congr rfl
        intro b hb
        obtain ⟨inFamily, strict⟩ := Finset.mem_filter.mp hb
        exact ih b strict inFamily
      have h := recurrence a ha
      change (a.card : ℤ) = residual a + ∑ b ∈ proper, residual b at h
      rw [sumEq] at h
      exact add_right_cancel (h.symm.trans cardEq)
  rw [union_card family closed, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun a ha => (unique a ha).symm)


end PvsNP.IntersectionClosedCoverage

theorem solution {Point : Type} [DecidableEq Point] (family : Finset (Finset Point))
    (closed : ∀ a ∈ family, ∀ b ∈ family, a ∩ b ∈ family)
    (residual : Finset Point → ℤ)
    (recurrence : ∀ a ∈ family,
      (a.card : ℤ) = residual a + ∑ b ∈ family.filter (· ⊂ a), residual b) :
    ((family.biUnion id).card : ℤ) = ∑ a ∈ family, residual a := by
  exact PvsNP.IntersectionClosedCoverage.union_card_from_residuals family closed residual recurrence
