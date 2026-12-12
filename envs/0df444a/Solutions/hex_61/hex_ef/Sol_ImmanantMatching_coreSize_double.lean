-- Prove2me | solution 1 for ImmanantMatching.coreSize_double
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:53:22.685753+00:00
-- url     : https://prove2.me/submissions/df88e562-6602-49d1-a834-05dead0f199e

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (s : Nat) : 2 * coreSize s = s * (s + 1) := by
  unfold coreSize
  have hdiv : s = 2 * (s / 2) + s % 2 := (Nat.div_add_mod s 2).symm
  have hmod : s % 2 = 0 ∨ s % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have : s * (s + 1) = 2 * ((s / 2) * (s + 1)) := by grind
    omega
  · have : s * (s + 1) = 2 * (s * (s / 2 + 1)) := by grind
    omega
