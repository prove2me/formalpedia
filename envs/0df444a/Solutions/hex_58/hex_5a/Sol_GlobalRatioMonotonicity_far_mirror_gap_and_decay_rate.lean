-- Prove2me | solution 1 for GlobalRatioMonotonicity.far_mirror_gap_and_decay_rate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:30:46.54804+00:00
-- url     : https://prove2.me/submissions/75e10c55-d22d-4028-825b-80e0ec55a67b

import Mathlib

theorem solution :
    let p0 : Rat := 101 / 200
    let gap : Rat := 7 / 20
    let beta0 : Rat := 1000 / 9
    let d1Floor : Rat := 49 / 100
    let detCoeff : Rat := 4 * (160 * 120 + 480 * 40) / (d1Floor * d1Floor)
    let crossCoeff : Rat := 6 * 19200
    let denChgCoeff : Rat := 160 * 480
    let assembled : Rat :=
      4 * crossCoeff / (d1Floor * d1Floor * beta0 * beta0 * beta0 * beta0 * beta0) +
      detCoeff * denChgCoeff / (d1Floor * d1Floor)
    (p0 + gap) * (p0 + gap) < 1 - p0 * p0 ∧
    (12 : Rat) / beta0 < 4 * gap ∧
    assembled < 300000000000 := by
  intro p0 gap beta0 d1Floor detCoeff crossCoeff denChgCoeff assembled
  simp only [p0, gap, beta0, d1Floor, detCoeff, crossCoeff, denChgCoeff, assembled]
  norm_num
