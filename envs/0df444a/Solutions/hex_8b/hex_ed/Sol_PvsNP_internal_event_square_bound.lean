-- Prove2me | solution 1 for PvsNP.internal_event_square_bound
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T10:45:36.044133+00:00
-- url     : https://prove2.me/submissions/b4a3c14d-90d2-4179-9ee7-fd2aec9d18d4

import Mathlib

set_option autoImplicit false

open scoped symmDiff

namespace SynchronizedCopiesSubmission

/-- Independent donor groups can supply several reads of a single word.
Only coordinates whose copies go to different groups need to be frozen. -/
theorem shared_word_of_frozen_cut {Pass Address Group Symbol : Type}
    (reference : Pass) (owner : Pass → Address → Group)
    (source : Address → Symbol) (donor : Group → Address → Symbol)
    (frozen : ∀ a, (∃ p q, owner p a ≠ owner q a) →
      ∀ p, donor (owner p a) a = source a) :
    ∃ word : Address → Symbol,
      (∀ p a, donor (owner p a) a = word a) ∧
      ∀ a, (∃ p q, owner p a ≠ owner q a) → word a = source a := by
  refine ⟨fun a => donor (owner reference a) a, ?_, ?_⟩
  · intro p a
    by_cases same : owner p a = owner reference a
    · rw [same]
    · have separates := frozen a ⟨p, reference, same⟩
      exact (separates p).trans (separates reference).symm
  · intro a split
    exact frozen a split reference

/-- Both reads of this event are assigned to one specified group. -/
def internalEvents {Address Group : Type} [DecidableEq Group] (events : Finset Address)
    (leftGroup rightGroup : Address → Group) (bucket : Group) : Finset Address :=
  events.filter (fun a => leftGroup a = bucket ∧ rightGroup a = bucket)

/-- If any left/right owner pair shares at most a bounded number of
events and each replay group can change only a bounded number of events,
the total editable content is limited by both owner counts. -/
theorem internal_event_square_bound {Address Left Right Group : Type}
    [Fintype Left] [Fintype Right] [Fintype Group] [DecidableEq Left] [DecidableEq Right]
    [DecidableEq Group] (events : Finset Address) (leftOwner : Address → Left)
    (rightOwner : Address → Right) (leftBucket : Left → Group)
    (rightBucket : Right → Group) (multiplicity budget : ℕ)
    (pairBound : ∀ l r,
      (events.filter (fun a => leftOwner a = l ∧ rightOwner a = r)).card ≤ multiplicity)
    (groupBound : ∀ g,
      (internalEvents events (leftBucket ∘ leftOwner) (rightBucket ∘ rightOwner) g).card
        ≤ budget) :
    (∑ g, (internalEvents events (leftBucket ∘ leftOwner) (rightBucket ∘ rightOwner) g).card)^2
      ≤ budget * multiplicity * Fintype.card Left * Fintype.card Right := by
  classical
  let leftSet := fun g => (Finset.univ : Finset Left).filter (fun l => leftBucket l = g)
  let rightSet := fun g => (Finset.univ : Finset Right).filter (fun r => rightBucket r = g)
  let both := fun g => internalEvents events (leftBucket ∘ leftOwner) (rightBucket ∘ rightOwner) g
  let fibre := fun (p : Left × Right) =>
    events.filter (fun a => leftOwner a = p.1 ∧ rightOwner a = p.2)
  have localBound (g : Group) :
      (both g).card ≤ multiplicity * (leftSet g).card * (rightSet g).card := by
    let pairs := leftSet g ×ˢ rightSet g
    have contained : both g ⊆ pairs.biUnion fibre := by
      intro a indexed
      obtain ⟨inEvents, leftIn, rightIn⟩ := Finset.mem_filter.mp indexed
      refine Finset.mem_biUnion.mpr ⟨(leftOwner a, rightOwner a), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, leftIn⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rightIn⟩⟩
      · exact Finset.mem_filter.mpr ⟨inEvents, rfl, rfl⟩
    calc
      _ ≤ (pairs.biUnion fibre).card := Finset.card_le_card contained
      _ ≤ ∑ p ∈ pairs, (fibre p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, multiplicity := Finset.sum_le_sum (fun p _ => pairBound p.1 p.2)
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, pairs, Finset.card_product]
        ac_rfl
  have square (g : Group) : (both g).card ^ 2 ≤
      (budget * multiplicity * (leftSet g).card) * (rightSet g).card := by
    simpa only [pow_two, mul_assoc] using (Nat.mul_le_mul (groupBound g) (localBound g))
  have sumsLeft : (∑ g, (leftSet g).card) = Fintype.card Left := by
    simpa [leftSet] using (Finset.card_eq_sum_card_fiberwise (f := leftBucket)
      (s := (Finset.univ : Finset Left)) (t := (Finset.univ : Finset Group))
      (fun _ _ => Finset.mem_univ _)).symm
  have sumsRight : (∑ g, (rightSet g).card) = Fintype.card Right := by
    simpa [rightSet] using (Finset.card_eq_sum_card_fiberwise (f := rightBucket)
      (s := (Finset.univ : Finset Right)) (t := (Finset.univ : Finset Group))
      (fun _ _ => Finset.mem_univ _)).symm
  have total := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (Finset.univ : Finset Group) (r := fun g => (both g).card)
    (f := fun g => budget * multiplicity * (leftSet g).card) (g := fun g => (rightSet g).card)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun g _ => square g)
  rw [← Finset.mul_sum, sumsLeft, sumsRight] at total
  exact total

end SynchronizedCopiesSubmission

theorem solution {Address Left Right Group : Type}
    [Fintype Left] [Fintype Right] [Fintype Group] [DecidableEq Left] [DecidableEq Right]
    [DecidableEq Group] (events : Finset Address) (leftOwner : Address → Left)
    (rightOwner : Address → Right) (leftBucket : Left → Group)
    (rightBucket : Right → Group) (multiplicity budget : ℕ)
    (pairBound : ∀ l r,
      (events.filter (fun a => leftOwner a = l ∧ rightOwner a = r)).card ≤ multiplicity)
    (groupBound : ∀ g,
      ((events.filter (fun a => leftBucket (leftOwner a) = g ∧ rightBucket (rightOwner a) = g))).card
        ≤ budget) :
    (∑ g, ((events.filter (fun a => leftBucket (leftOwner a) = g ∧ rightBucket (rightOwner a) = g))).card)^2
      ≤ budget * multiplicity * Fintype.card Left * Fintype.card Right := by
  exact SynchronizedCopiesSubmission.internal_event_square_bound events leftOwner rightOwner leftBucket rightBucket multiplicity budget pairBound groupBound

#print axioms solution
