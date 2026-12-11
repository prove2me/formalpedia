-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm28_KN_universal_c2_coh_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:39:41.719149+00:00
-- url     : https://prove2.me/submissions/0f50ca28-45fe-4a43-b9f7-94a2d8c81a1a

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem solution :
    let num (N : Int) := N * N * N * (N + 2)
    let den (N : Int) := 4 * (N - 1) * (N + 1) * (N + 1)
    (num 2 * 9 = den 2 * 8) /\
    (num 3 * 128 = den 3 * 135) /\
    (num 4 * 25 = den 4 * 32) /\
    (num 5 * 576 = den 5 * 875) := by
  intro num den
  simp only [num, den]
  norm_num
