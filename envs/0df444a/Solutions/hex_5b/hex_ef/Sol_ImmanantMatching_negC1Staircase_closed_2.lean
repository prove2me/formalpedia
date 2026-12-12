-- Prove2me | solution 2 for ImmanantMatching.negC1Staircase_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:56:11.077332+00:00
-- url     : https://prove2.me/submissions/b0a7e3bc-5d4e-4043-9cea-47a524b055ff

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (s : Nat) : ∀ w : Nat,
    negC1Staircase s w = (w : Int) * (2 * (w : Int) + 2 * (s : Int) - 1)
  | 0 => by simp [negC1Staircase]
  | w + 1 => by
    have ih := solution s w
    simp [negC1Staircase, ih]
    grind
