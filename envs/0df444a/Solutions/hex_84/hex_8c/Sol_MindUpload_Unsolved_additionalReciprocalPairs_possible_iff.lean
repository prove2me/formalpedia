-- Prove2me | solution 1 for MindUpload.Unsolved.additionalReciprocalPairs_possible_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T09:03:26.849538+00:00
-- url     : https://prove2.me/submissions/be0c1dd1-c776-4706-b157-ebf35fb33b39

import Mathlib.Data.Nat.Basic
namespace MindUpload.Unsolved

theorem additionalReciprocalPairs_possible_iff
    (oneAway bothUnknown blockedSlots missingPositives extraReciprocal : ℕ) :
    (∃ x y z w : ℕ,
      x ≤ oneAway ∧ y + z ≤ bothUnknown ∧ w ≤ blockedSlots ∧
      x + y = extraReciprocal ∧ x + 2 * y + z + w = missingPositives) ↔
    missingPositives - (bothUnknown + blockedSlots) ≤ extraReciprocal ∧
    extraReciprocal ≤ min (oneAway + bothUnknown)
      (min missingPositives ((missingPositives + oneAway) / 2)) := by
  constructor
  · rintro ⟨x, y, z, w, h1, h2, h3, h4, h5⟩
    omega
  · intro h
    refine ⟨extraReciprocal - (extraReciprocal - oneAway), extraReciprocal - oneAway,
      min (bothUnknown - (extraReciprocal - oneAway))
        (missingPositives - extraReciprocal - (extraReciprocal - oneAway)),
      missingPositives - extraReciprocal - (extraReciprocal - oneAway) -
        min (bothUnknown - (extraReciprocal - oneAway))
          (missingPositives - extraReciprocal - (extraReciprocal - oneAway)),
      ?_, ?_, ?_, ?_, ?_⟩ <;> omega
end MindUpload.Unsolved

open MindUpload.Unsolved in
theorem solution
    (oneAway bothUnknown blockedSlots missingPositives extraReciprocal : ℕ) :
    (∃ x y z w : ℕ,
      x ≤ oneAway ∧ y + z ≤ bothUnknown ∧ w ≤ blockedSlots ∧
      x + y = extraReciprocal ∧ x + 2 * y + z + w = missingPositives) ↔
    missingPositives - (bothUnknown + blockedSlots) ≤ extraReciprocal ∧
    extraReciprocal ≤ min (oneAway + bothUnknown)
      (min missingPositives ((missingPositives + oneAway) / 2)) :=
  MindUpload.Unsolved.additionalReciprocalPairs_possible_iff _ _ _ _ _
