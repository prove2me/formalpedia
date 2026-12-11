-- Prove2me | solution 2 for GlobalRatioMonotonicity.lemma23_polynomial_quotient_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:38:56.650181+00:00
-- url     : https://prove2.me/submissions/5cf15bd0-b00c-4a23-b711-4302dbfa3002

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (h : Rat) :
    let PA := 1 - (3 / 8) * h - (15 / 128) * h^2 - (105 / 1024) * h^3 - (4725 / 32768) * h^4
    let PB := 1 - (15 / 8) * h + (105 / 128) * h^2 + (315 / 1024) * h^3 + (10395 / 32768) * h^4
    let Q4 := 1 - (3 / 2) * h + (3 / 8) * h^2 + (3 / 8) * h^3 + (63 / 128) * h^4
    let R := (3321 / 65536 : Rat) + (39375 / 262144) * h + (27405 / 262144) * h^2 + (297675 / 4194304) * h^3
    PB - PA * Q4 = h^5 * R := by
  grind
