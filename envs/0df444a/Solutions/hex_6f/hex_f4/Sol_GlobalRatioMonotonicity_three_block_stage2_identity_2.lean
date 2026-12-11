-- Prove2me | solution 2 for GlobalRatioMonotonicity.three_block_stage2_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:37:09.659321+00:00
-- url     : https://prove2.me/submissions/2ba9a376-60a2-4fdb-a6de-b0787be484bf

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (kap a b e f g k u v y w x z : Rat) :
    let d1 := a + b
    let d := d1 + e
    let X1_num := kap * (d1 * (w + x) - (f + g) * (u + v))
    let Crest_num := kap * (d1 * d * (d1 * z - (f + g) * y) + d1 * (u + v + y) * (e * (f + g) - d1 * k))
    let Xfull_num := kap * (d * (w + x + z) - (f + g + k) * (u + v + y))
    d1 * d1 * Xfull_num = d1 * d * X1_num + Crest_num := by
  grind
