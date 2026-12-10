-- Prove2me | solution 1 for BrauerEPRMatching.twisted_matching_beats_random
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:57:33.329659+00:00
-- url     : https://prove2.me/submissions/cd760bad-e3fe-4432-b816-d6ee6e76d37d

import Mathlib.Tactic

theorem solution (d Delta : Int) (hd : 2 ≤ d) :
    Delta + 1 + (d - 1) < Delta + 1 + (d * d - 1) := by
  nlinarith
