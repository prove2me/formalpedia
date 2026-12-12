-- Prove2me | solution 1 for TreeCoverHarmonicSharp.hasElem_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:05:50.667335+00:00
-- url     : https://prove2.me/submissions/6c7d3ac3-483b-47bb-b546-4c5d45121293

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution (x : Nat) : ∀ xs : List Nat, hasElem x xs = true ↔ x ∈ xs := by
  intro xs
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons y ys ih =>
    unfold hasElem
    constructor
    · intro h
      cases hxy : (x == y)
      · rw [hxy, Bool.false_or] at h
        exact List.Mem.tail y (ih.mp h)
      · have heq : x = y := beq_iff_eq.mp hxy
        subst heq; exact List.Mem.head ys
    · intro h
      cases h with
      | head =>
        have hxy : (x == x) = true := beq_iff_eq.mpr rfl
        rw [hxy, Bool.true_or]
      | tail _ ht =>
        rw [ih.mpr ht, Bool.or_true]
