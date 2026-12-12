-- Prove2me | solution 1 for MindUpload.FallbackOrder.exactFallbackPriorityGap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:43:31.01031+00:00
-- url     : https://prove2.me/submissions/f24c7be3-1285-49e6-848c-86e51e663a78

import Mathlib.Tactic.Ring

theorem solution
    (A B O D CA CB delta : ℤ) :
    let p := (D+delta)/2
    let q := (D-delta)/2
    (∃ p' q' j a b : ℤ,
      0 ≤ p' ∧ 0 ≤ q' ∧ 0 ≤ j ∧ j+p'+q' ≤ O ∧
      0 ≤ a ∧ a ≤ A ∧ 0 ≤ b ∧ b ≤ B ∧
      p'+q'=D ∧ p'-q'=delta ∧ j+p'+a=CA ∧ j+q'+b=CB) ↔
    0 ≤ D ∧ D ≤ O ∧ -D ≤ delta ∧ delta ≤ D ∧ (D+delta)%2=0 ∧
      max 0 (max (CA-p-A) (CB-q-B)) ≤ min (O-D) (min (CA-p) (CB-q))
      ∧ 0 ≤ A ∧ 0 ≤ B := by
  intro p q
  constructor
  · rintro ⟨p', q', j, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    simp only [p, q]
    omega
  · intro h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    simp only [p, q] at h6
    refine ⟨(D+delta)/2, (D-delta)/2, max 0 (max (CA-(D+delta)/2-A) (CB-(D-delta)/2-B)),
      CA - max 0 (max (CA-(D+delta)/2-A) (CB-(D-delta)/2-B)) - (D+delta)/2,
      CB - max 0 (max (CA-(D+delta)/2-A) (CB-(D-delta)/2-B)) - (D-delta)/2, ?_⟩
    omega
