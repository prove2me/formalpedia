-- Prove2me | solution 1 for GlobalRatioMonotonicity.three_block_stage2_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:26:55.622207+00:00
-- url     : https://prove2.me/submissions/e37f71c2-f020-4632-a0c8-0c6dc90c70b0

import Mathlib.Tactic.Ring
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (kap a b e f g k u v y w x z : Rat) :
    let d1 := a + b
    let d := d1 + e
    let X1_num := kap * (d1 * (w + x) - (f + g) * (u + v))
    let Crest_num := kap * (d1 * d * (d1 * z - (f + g) * y) + d1 * (u + v + y) * (e * (f + g) - d1 * k))
    let Xfull_num := kap * (d * (w + x + z) - (f + g + k) * (u + v + y))
    d1 * d1 * Xfull_num = d1 * d * X1_num + Crest_num := by
  intro d1 d X1_num Crest_num Xfull_num
  simp only [d1, d, X1_num, Crest_num, Xfull_num]; ring
