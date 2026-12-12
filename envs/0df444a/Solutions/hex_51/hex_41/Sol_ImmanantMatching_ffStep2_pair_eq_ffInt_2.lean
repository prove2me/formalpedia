-- Prove2me | solution 2 for ImmanantMatching.ffStep2_pair_eq_ffInt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:55:54.38243+00:00
-- url     : https://prove2.me/submissions/e58c1754-e4e7-4eec-ad1c-bdd538f2900f

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (n : Int) : ∀ k : Nat,
    ffStep2 n k * ffStep2 (n - 1) k = ffInt n (2 * k)
  | 0 => by simp [ffStep2, ffInt]
  | k + 1 => by
    have ih := solution n k
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h2]
    simp [ffStep2, ffInt]
    rw [← ih]
    grind
