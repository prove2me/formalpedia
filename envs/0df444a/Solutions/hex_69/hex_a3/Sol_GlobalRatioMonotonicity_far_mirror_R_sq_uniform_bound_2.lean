-- Prove2me | solution 2 for GlobalRatioMonotonicity.far_mirror_R_sq_uniform_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:40:43.088478+00:00
-- url     : https://prove2.me/submissions/c621452c-bf1d-465d-aa78-b8fb3ecbff7c

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution {p Pp Qp : Rat}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 101 / 200)
    (hP0 : 0 ≤ Pp) (hP1 : Pp ≤ 8 / 25)
    (hQ0 : 0 ≤ Qp) (hQ1 : Qp ≤ 8 / 25) :
    p * p * (1 - Pp - Qp) + Pp * Qp ≤ (101 / 200 : Rat) * (101 / 200) := by
  let p0 : Rat := 101 / 200
  have hp_sq : p * p ≤ p0 * p0 := by
    have hdiff : 0 ≤ (p0 - p) * (p0 + p) := Rat.mul_nonneg (by grind) (by grind)
    grind
  have h1m : 0 ≤ 1 - Pp - Qp := by grind
  have hstep1 : p * p * (1 - Pp - Qp) ≤ p0 * p0 * (1 - Pp - Qp) := by
    have hdiff : 0 ≤ (p0 * p0 - p * p) * (1 - Pp - Qp) := Rat.mul_nonneg (by grind) h1m
    grind
  -- Now p0^2 (1 - Pp - Qp) + Pp Qp - p0^2 = -Pp*(p0^2 - Qp) - Qp*(p0^2 - Pp) + Pp*Qp?
  -- Better: rewrite p0^2 - (p0^2*(1 - Pp - Qp) + Pp*Qp) = Pp*(p0^2 - Qp/2) + Qp*(p0^2 - Pp/2) >= 0!
  have hA : 0 ≤ Pp * (p0 * p0 - Qp / 2) := Rat.mul_nonneg hP0 (by grind)
  have hB : 0 ≤ Qp * (p0 * p0 - Pp / 2) := Rat.mul_nonneg hQ0 (by grind)
  have _ := hP1
  have _ := hQ1
  grind
