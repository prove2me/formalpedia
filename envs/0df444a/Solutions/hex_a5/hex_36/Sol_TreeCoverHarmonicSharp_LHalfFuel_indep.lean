-- Prove2me | solution 1 for TreeCoverHarmonicSharp.LHalfFuel_indep
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:09:22.428492+00:00
-- url     : https://prove2.me/submissions/094964f0-37fe-4182-b773-c77fa5c77a1d

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution (f1 f2 k : Nat) (h1 : k ≤ f1) (h2 : k ≤ f2) :
    LHalfFuel f1 k = LHalfFuel f2 k := by
  induction k using Nat.strongRecOn generalizing f1 f2 with
  | ind k ih =>
    cases f1 with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      cases f2 <;> rfl
    | succ g1 =>
      cases f2 with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; rfl
      | succ g2 =>
        unfold LHalfFuel
        by_cases hle : k ≤ 24
        · simp only [hle, ↓reduceIte]
        · simp only [hle, ↓reduceIte]
          have hstep := ih ((k + 1) / 2) (by omega) g1 g2 (by omega) (by omega)
          rw [hstep]
