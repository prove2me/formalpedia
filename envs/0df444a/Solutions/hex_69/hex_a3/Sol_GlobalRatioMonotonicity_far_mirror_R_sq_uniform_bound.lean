-- Prove2me | solution 1 for GlobalRatioMonotonicity.far_mirror_R_sq_uniform_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:38:52.738732+00:00
-- url     : https://prove2.me/submissions/89d9a2cf-f8ae-4f4d-9dd3-bdd0a6e7cf29

import Mathlib.Tactic
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution {p Pp Qp : Rat}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 101 / 200)
    (hP0 : 0 ≤ Pp) (hP1 : Pp ≤ 8 / 25)
    (hQ0 : 0 ≤ Qp) (hQ1 : Qp ≤ 8 / 25) :
    p * p * (1 - Pp - Qp) + Pp * Qp ≤ (101 / 200 : Rat) * (101 / 200) := by
  have h1 : p * p ≤ (101/200 : Rat) * (101/200) := by nlinarith
  have h2 : 0 ≤ 1 - Pp - Qp := by linarith
  have h3 : p * p * (1 - Pp - Qp) ≤ (101/200 : Rat) * (101/200) * (1 - Pp - Qp) := by
    exact mul_le_mul_of_nonneg_right h1 h2
  nlinarith [mul_nonneg hP0 hQ0, mul_le_mul hP1 hQ1 hQ0 (by norm_num : (0:Rat) ≤ 8/25)]
