-- Prove2me | solution 1 for ImmanantMatching.twoCol_odd_mobius_disc_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:59:35.816536+00:00
-- url     : https://prove2.me/submissions/08198216-d440-40a3-90d7-e9154438caf4

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Mathlib

open ImmanantMatching

theorem solution (m : Int) (hm : m ≥ 2) :
    (2 * m * (m - 1)) ^ 2 - 4 * ((m + 2) * (m - 1)) * (m * (m - 1)) = -8 * m * (m - 1) ^ 2 ∧
    -8 * m * (m - 1) ^ 2 < 0 := by
  refine ⟨by ring, ?_⟩
  have h1 : 0 < m := by omega
  have h0 : 0 < m - 1 := by omega
  have h2 : 0 < (m - 1) ^ 2 := by positivity
  nlinarith
