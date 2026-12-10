-- Prove2me | solution 1 for BrauerEPRMatching.pure_algo_beats_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:01:19.057398+00:00
-- url     : https://prove2.me/submissions/04cfb772-fb72-4aec-bae4-c1d270344270

import Mathlib.Tactic

theorem solution (d : Int) :
    d < d + 1 := by omega
