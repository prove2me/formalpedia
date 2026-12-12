-- Prove2me | solution 1 for TreeCoverHarmonicSharp.LHalf_unfold
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:07:38.681727+00:00
-- url     : https://prove2.me/submissions/a3b8291c-0c07-422f-a368-b155eae32f48

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

private theorem fuel_ge_k (k : Nat) : ∀ f g, k ≤ f → k ≤ g →
    LHalfFuel f k = LHalfFuel g k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro f g hf hg
    by_cases h : k ≤ 24
    · cases f <;> cases g <;> simp [LHalfFuel, h]
    · cases f with
      | zero => omega
      | succ f =>
        cases g with
        | zero => omega
        | succ g =>
          simp only [LHalfFuel, if_neg h]
          rw [ih ((k + 1) / 2) (by omega) f g (by omega) (by omega)]

theorem solution (k : Nat) (hk : 25 ≤ k) :
    LHalf k = LHalf ((k + 1) / 2) + bGrid (k / 2) := by
  unfold LHalf
  cases k with
  | zero => omega
  | succ k =>
    rw [LHalfFuel, if_neg (by omega)]
    rw [fuel_ge_k ((k.succ + 1) / 2) k ((k.succ + 1) / 2) (by omega) (Nat.le_refl _)]
