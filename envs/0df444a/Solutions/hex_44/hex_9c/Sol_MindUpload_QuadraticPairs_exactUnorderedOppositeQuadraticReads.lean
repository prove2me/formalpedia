-- Prove2me | solution 1 for MindUpload.QuadraticPairs.exactUnorderedOppositeQuadraticReads
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:38:31.798271+00:00
-- url     : https://prove2.me/submissions/02733559-4bcd-45af-bc02-27f7e998f79f

import Mathlib.Tactic.Ring

theorem solution (x y u v : ℤ) :
    (∃ a b c : ℤ,
      ((x=c+a+b ∧ y=c-a+b) ∨ (y=c+a+b ∧ x=c-a+b)) ∧
      ((u=c+2*a+4*b ∧ v=c-2*a+4*b) ∨ (v=c+2*a+4*b ∧ u=c-2*a+4*b))) ↔
    (x+y)%2=0 ∧ (u+v-x-y)%6=0 ∧
      (u-v=2*(x-y) ∨ u-v= -2*(x-y)) := by
  constructor
  · rintro ⟨a, b, c, h1, h2⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(x-y)/2, (u+v-x-y)/6, (x+y)/2 - (u+v-x-y)/6, ?_⟩
    omega

