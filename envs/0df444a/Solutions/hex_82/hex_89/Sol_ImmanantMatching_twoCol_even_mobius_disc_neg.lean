-- Prove2me | solution 1 for ImmanantMatching.twoCol_even_mobius_disc_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:00:02.287071+00:00
-- url     : https://prove2.me/submissions/6e05c6b7-b50d-4040-bd49-65e6f7a15b71

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Mathlib

open ImmanantMatching

theorem solution (m : Int) (hm : m ≥ 2) :
    (2 * m * (m - 2)) ^ 2 - 4 * (m * (m - 1)) ^ 2 = -4 * m ^ 2 * (2 * m - 3) ∧
    -4 * m ^ 2 * (2 * m - 3) < 0 := by
  refine ⟨by ring, ?_⟩
  have h1 : 0 < m ^ 2 := by positivity
  have h2 : 0 < 2 * m - 3 := by omega
  nlinarith
