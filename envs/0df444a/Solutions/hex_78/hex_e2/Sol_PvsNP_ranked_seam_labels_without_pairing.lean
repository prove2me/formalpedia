-- Prove2me | solution 1 for PvsNP.ranked_seam_labels_without_pairing
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T04:39:36.663355+00:00
-- url     : https://prove2.me/submissions/00d7b2af-34bc-4394-bb00-40faf10e17c5

import Mathlib

set_option autoImplicit false

namespace PvsNP.CompressedSeamMatching

/-- To check totality of a finite pairing, the verifier can count it
and test injectivity and support, without computing either projection. -/
theorem matching_projects_onto {A B : Type*} [DecidableEq A] [DecidableEq B]
    (left : Finset A) (right : Finset B) (matching : Finset (A × B))
    (supported : ∀ pair ∈ matching, pair.1 ∈ left ∧ pair.2 ∈ right)
    (leftUnique : Set.InjOn Prod.fst (↑matching : Set (A × B)))
    (rightUnique : Set.InjOn Prod.snd (↑matching : Set (A × B)))
    (leftSize : matching.card = left.card) (rightSize : matching.card = right.card) :
    matching.image Prod.fst = left ∧ matching.image Prod.snd = right := by
  constructor
  · apply Finset.eq_of_subset_of_card_le
    · intro a occurs
      obtain ⟨pair, mem, rfl⟩ := Finset.mem_image.mp occurs
      exact (supported pair mem).1
    · rw [Finset.card_image_of_injOn leftUnique, leftSize]
  · apply Finset.eq_of_subset_of_card_le
    · intro b occurs
      obtain ⟨pair, mem, rfl⟩ := Finset.mem_image.mp occurs
      exact (supported pair mem).2
    · rw [Finset.card_image_of_injOn rightUnique, rightSize]

/-- A full order-preserving match pairs slots at the same event rank.
Unmatched slots can be erased on either side. -/
theorem matched_slot_same_event_rank
    (left right : Finset ℕ) (matching : Finset (ℕ × ℕ))
    (leftFull : matching.image Prod.fst = left) (rightFull : matching.image Prod.snd = right)
    (leftUnique : Set.InjOn Prod.fst (↑matching : Set (ℕ × ℕ)))
    (rightUnique : Set.InjOn Prod.snd (↑matching : Set (ℕ × ℕ)))
    (ordered : ∀ a ∈ matching, ∀ b ∈ matching, a.1 < b.1 → a.2 < b.2)
    (point : ℕ × ℕ) (pointMem : point ∈ matching) :
    (left.filter (· < point.1)).card = (right.filter (· < point.2)).card := by
  let earlier := matching.filter (fun a => a.1 < point.1)
  have before_iff (a : ℕ × ℕ) (mem : a ∈ matching) : a.1 < point.1 ↔ a.2 < point.2 := by
    refine ⟨ordered a mem point pointMem, ?_⟩
    intro beforeRight
    rcases lt_trichotomy a.1 point.1 with smaller | same | larger
    · exact smaller
    · have equal := leftUnique (show a ∈ (↑matching : Set (ℕ × ℕ)) from mem)
        (show point ∈ (↑matching : Set (ℕ × ℕ)) from pointMem) same
      rw [equal] at beforeRight
      exact (lt_irrefl _ beforeRight).elim
    · have reverse := ordered point pointMem a mem larger
      exact (lt_asymm beforeRight reverse).elim
  have leftImage : earlier.image Prod.fst = left.filter (· < point.1) := by
    ext i
    constructor
    · intro mem
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨inMatching, earlierLeft⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨?_, earlierLeft⟩
      rw [← leftFull]
      exact Finset.mem_image.mpr ⟨a, inMatching, rfl⟩
    · intro mem
      obtain ⟨inLeft, earlierLeft⟩ := Finset.mem_filter.mp mem
      rw [← leftFull] at inLeft
      obtain ⟨a, inMatching, rfl⟩ := Finset.mem_image.mp inLeft
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨inMatching, earlierLeft⟩, rfl⟩
  have rightImage : earlier.image Prod.snd = right.filter (· < point.2) := by
    ext j
    constructor
    · intro mem
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨inMatching, earlierLeft⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨?_, (before_iff a inMatching).mp earlierLeft⟩
      rw [← rightFull]
      exact Finset.mem_image.mpr ⟨a, inMatching, rfl⟩
    · intro mem
      obtain ⟨inRight, earlierRight⟩ := Finset.mem_filter.mp mem
      rw [← rightFull] at inRight
      obtain ⟨a, inMatching, rfl⟩ := Finset.mem_image.mp inRight
      exact Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨inMatching, (before_iff a inMatching).mpr earlierRight⟩, rfl⟩
  have subset : (↑earlier : Set (ℕ × ℕ)) ⊆ ↑matching := by
    intro a ha
    exact (Finset.mem_filter.mp ha).1
  rw [← leftImage, ← rightImage, Finset.card_image_of_injOn (leftUnique.mono subset),
    Finset.card_image_of_injOn (rightUnique.mono subset)]

def eventRank (positions : Finset ℕ) (slot : ℕ) : ℕ :=
  (positions.filter (· < slot)).card

/-- The checks give equality of the labels at every ordered event rank,
represented by the same finite set of `(rank, label)` pairs. -/
theorem matching_gives_exact_ranked_labels {Label : Type*} [DecidableEq Label]
    (left right : Finset ℕ) (matching : Finset (ℕ × ℕ))
    (leftLabel rightLabel : ℕ → Label)
    (supported : ∀ pair ∈ matching, pair.1 ∈ left ∧ pair.2 ∈ right)
    (leftUnique : Set.InjOn Prod.fst (↑matching : Set (ℕ × ℕ)))
    (rightUnique : Set.InjOn Prod.snd (↑matching : Set (ℕ × ℕ)))
    (leftSize : matching.card = left.card) (rightSize : matching.card = right.card)
    (ordered : ∀ a ∈ matching, ∀ b ∈ matching, a.1 < b.1 → a.2 < b.2)
    (labels : ∀ pair ∈ matching, leftLabel pair.1 = rightLabel pair.2) :
    left.image (fun i => (eventRank left i, leftLabel i)) =
      right.image (fun j => (eventRank right j, rightLabel j)) := by
  obtain ⟨leftFull, rightFull⟩ := matching_projects_onto left right matching supported
    leftUnique rightUnique leftSize rightSize
  have pair_equal (p : ℕ × ℕ) (mem : p ∈ matching) :
      (eventRank left p.1, leftLabel p.1) = (eventRank right p.2, rightLabel p.2) :=
    Prod.ext (matched_slot_same_event_rank left right matching leftFull rightFull
      leftUnique rightUnique ordered p mem) (labels p mem)
  ext item
  constructor
  · intro hi
    obtain ⟨i, mem, rfl⟩ := Finset.mem_image.mp hi
    rw [← leftFull] at mem
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_image.mpr ⟨p.2, (supported p hp).2, (pair_equal p hp).symm⟩
  · intro hi
    obtain ⟨j, mem, rfl⟩ := Finset.mem_image.mp hi
    rw [← rightFull] at mem
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_image.mpr ⟨p.1, (supported p hp).1, pair_equal p hp⟩

/-- A verifier can check equality of ranked streams by ruling out
equal-rank, different-label pairs. The increasing match is used only in
the soundness proof and need not be part of the certificate. -/
theorem same_ranks_checked_without_a_matching {Label : Type*} [DecidableEq Label]
    (left right : Finset ℕ) (leftLabel rightLabel : ℕ → Label)
    (sameSize : left.card = right.card)
    (noMismatch : ∀ i ∈ left, ∀ j ∈ right, eventRank left i = eventRank right j →
      leftLabel i = rightLabel j) :
    left.image (fun i => (eventRank left i, leftLabel i)) =
      right.image (fun j => (eventRank right j, rightLabel j)) := by
  classical
  let a := left.orderIsoOfFin rfl
  let b := right.orderIsoOfFin sameSize.symm
  let pair (i : Fin left.card) : ℕ × ℕ := ((a i).val, (b i).val)
  let matching := Finset.univ.image pair
  have supported (p : ℕ × ℕ) (mem : p ∈ matching) : p.1 ∈ left ∧ p.2 ∈ right := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp mem
    exact ⟨(a i).property, (b i).property⟩
  have firstInj : Function.Injective (fun i => (a i).val) :=
    Subtype.val_injective.comp a.injective
  have secondInj : Function.Injective (fun i => (b i).val) :=
    Subtype.val_injective.comp b.injective
  have leftUnique : Set.InjOn Prod.fst (↑matching : Set (ℕ × ℕ)) := by
    intro u hu v hv same
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact congrArg pair (firstInj same)
  have rightUnique : Set.InjOn Prod.snd (↑matching : Set (ℕ × ℕ)) := by
    intro u hu v hv same
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact congrArg pair (secondInj same)
  have leftSize : matching.card = left.card := by
    have pairInj : Function.Injective pair := fun _ _ same => firstInj (congrArg Prod.fst same)
    simp [matching, Finset.card_image_of_injective _ pairInj]
  have rightSize := leftSize.trans sameSize
  have ordered (u : ℕ × ℕ) (hu : u ∈ matching) (v : ℕ × ℕ) (hv : v ∈ matching)
      (strict : u.1 < v.1) : u.2 < v.2 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    change (a i : ℕ) < (a j : ℕ) at strict
    exact b.strictMono (a.lt_iff_lt.mp strict)
  obtain ⟨leftFull, rightFull⟩ := matching_projects_onto left right matching supported
    leftUnique rightUnique leftSize rightSize
  apply matching_gives_exact_ranked_labels left right matching leftLabel rightLabel supported
    leftUnique rightUnique leftSize rightSize ordered
  intro p mem
  exact noMismatch p.1 (supported p mem).1 p.2 (supported p mem).2
    (matched_slot_same_event_rank left right matching leftFull rightFull leftUnique rightUnique
      ordered p mem)

end PvsNP.CompressedSeamMatching

theorem solution {Label : Type*} [DecidableEq Label]
    (left right : Finset ℕ) (leftLabel rightLabel : ℕ → Label)
    (sameSize : left.card = right.card) :
    let rank := fun (positions : Finset ℕ) (point : ℕ) => (positions.filter (· < point)).card
    (∀ i ∈ left, ∀ j ∈ right, rank left i = rank right j → leftLabel i = rightLabel j) →
    left.image (fun i => (rank left i, leftLabel i)) =
      right.image (fun j => (rank right j, rightLabel j)) := by 
  exact PvsNP.CompressedSeamMatching.same_ranks_checked_without_a_matching left right leftLabel rightLabel sameSize

#print axioms solution
